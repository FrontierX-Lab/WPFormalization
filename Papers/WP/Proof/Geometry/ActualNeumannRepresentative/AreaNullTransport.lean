import Papers.WP.Proof.Geometry.ActualDomainWeakEnergy.DomainWeakEnergy

/-! Null-set transport on the original actual quotient and physical H² area.
The countable local isometry cover supplies the quotient-to-upstairs direction;
the strictly positive hyperbolic density supplies its coordinate converse. -/

noncomputable section

open MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem orbit_projection_ae {P : OrbitSurface Γ → Prop}
    (h : ∀ᵐ x ∂OrbitSurface.area Γ, P x) :
    ∀ᵐ z : ℍ ∂volume, P (OrbitSurface.projection Γ z) := by
  choose r hr hi hmp using OrbitSurface.exists_ball_projection_isometry_measurePreserving Γ
  obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover
    (fun z : ℍ => ball z (r z)) (fun _ => isOpen_ball)
    (by intro z _; exact mem_iUnion.mpr ⟨z, mem_ball_self (hr z)⟩)
  have hcover : (⋃ n : ℕ, ball (c n) (r (c n))) = univ :=
    eq_univ_of_forall fun z => hc (mem_univ z)
  have hlocal : ∀ n : ℕ, ∀ᵐ z : ℍ ∂volume.restrict (ball (c n) (r (c n))),
      P (OrbitSurface.projection Γ z) := fun n =>
    (hmp (c n)).quasiMeasurePreserving.ae (ae_restrict_of_ae h)
  have hwhole := (ae_restrict_iUnion_iff _ _).mpr hlocal
  simpa only [hcover, Measure.restrict_univ] using hwhole

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem plane_ae_of_upperHalfPlane_ae {P : Plane → Prop}
    (h : ∀ᵐ z : ℍ ∂volume, P (z.re, z.im)) :
    ∀ᵐ p ∂volume.restrict upperPlane, P p := by
  let flat : Measure ℍ := (volume : Measure ℂ).comap UpperHalfPlane.coe
  have hpositive : ∀ᵐ z : ℍ ∂flat,
      (↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) : ℝ≥0∞) ≠ 0 :=
    Filter.Eventually.of_forall fun z => by
      exact ENNReal.coe_ne_zero.mpr
        (pow_ne_zero 2 (one_div_ne_zero (NNReal.ne_iff.mp z.im_ne_zero)))
  have hcont : Continuous (fun z : ℍ => (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) := by
    refine .pow (.div₀ continuous_const ?_ ?_) _
    · exact UpperHalfPlane.continuous_im.subtype_mk _
    · exact fun z => NNReal.ne_iff.mp z.im_ne_zero
  have hd : flat ≪ (volume : Measure ℍ) :=
    withDensity_absolutelyContinuous' hcont.measurable.coe_nnreal_ennreal.aemeasurable hpositive
  have he : MeasurableEmbedding (fun z : ℍ => (z.re, z.im)) :=
    Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding.comp
      UpperHalfPlane.measurableEmbedding_coe
  have hmap : flat.map (fun z : ℍ => (z.re, z.im)) = volume.restrict upperPlane := by
    change flat.map (Complex.equivRealProdCLM ∘ UpperHalfPlane.coe) = _
    rw [← Measure.map_map Complex.equivRealProdCLM.continuous.measurable
      UpperHalfPlane.measurable_coe]
    change (((volume : Measure ℂ).comap UpperHalfPlane.coe).map UpperHalfPlane.coe).map
      Complex.equivRealProdCLM = _
    rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]
    have hrange : range UpperHalfPlane.coe = Complex.equivRealProdCLM ⁻¹' upperPlane := by
      ext z
      simp [UpperHalfPlane.range_coe, upperPlane]
    have hupper : MeasurableSet upperPlane :=
      (isOpen_lt continuous_const continuous_snd).measurableSet
    rw [hrange, ← Measure.restrict_map Complex.equivRealProdCLM.continuous.measurable hupper]
    exact congrArg (fun μ : Measure Plane => μ.restrict upperPlane)
      Complex.volume_preserving_equiv_real_prod.map_eq
  rw [← hmap, he.ae_map_iff]
  exact hd.ae_le h

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem plane_restrict_ae_of_upperHalfPlane_ae {Omega : Set Plane}
    (hOmega : MeasurableSet Omega) (hsub : Omega ⊆ upperPlane) {P : Plane → Prop}
    (h : ∀ᵐ z : ℍ ∂volume, (z.re, z.im) ∈ Omega → P (z.re, z.im)) :
    ∀ᵐ p ∂volume.restrict Omega, P p := by
  have hupper : MeasurableSet upperPlane :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  have hplane := (ae_restrict_iff' hupper).mp
    (plane_ae_of_upperHalfPlane_ae (P := fun p => p ∈ Omega → P p) h)
  apply (ae_restrict_iff' hOmega).mpr
  filter_upwards [hplane] with p hp
  intro hpO
  exact hp (hsub hpO) hpO

end WP.V5.Stage1.FermiCollar
