import Papers.WP.Proof.Geometry.ActualShortCollarSelection.BufferedFamily

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ShortCollarSelection
open Set Metric WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification FreeLoops WP.Geometry.HyperbolicCollar
open WP.V5.Spectral.CollarInflation WP.V5.Stage1.FermiCollar
open scoped UpperHalfPlane MatrixGroups
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] in
lemma class_period_upstairs (c:Classes.Primitive Γ) (r theta:ℝ):
    (classDeck Γ c:SL(2,ℝ)) •
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c) •
        fermiPoint r (translationLength (classDeck Γ c)*theta))=
    conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c) •
      fermiPoint r (translationLength (classDeck Γ c)*(theta+1)):=by
  let A:SL(2,ℝ):=classDeck Γ c
  let P:=conjugator A (classDeck_hyperbolic Γ c)
  let ell:=translationLength A
  have hmove:A • (P • fermiPoint r (ell*theta))=
      P • (diagonal ell • fermiPoint r (ell*theta)):=by
    apply (isometry_smul ℍ P⁻¹).injective
    have h:=normalized_hyperbolic_power_action A (classDeck_hyperbolic Γ c) (1:ℤ)
      (P • fermiPoint r (ell*theta))
    simpa only [P,ell,zpow_one,Int.cast_one,one_mul,inv_smul_smul] using h
  change A • (P • fermiPoint r (ell*theta))=P • fermiPoint r (ell*(theta+1))
  rw [hmove,diagonal_smul,←fermiPoint_period_one]

omit [DiscreteTopology Γ] in
/-- Genuine original period one, derived from the ACTUAL selected deck. -/
theorem class_buffer_period_one (c:Classes.Primitive Γ) (r:ℝ):
    Function.Periodic
      (fun theta:ℝ=>actualFermiMap Γ
        (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
        (translationLength (classDeck Γ c)) (r,theta)) 1:=by
  intro theta
  unfold actualFermiMap
  dsimp only
  rw [←class_period_upstairs Γ c r theta]
  exact OrbitSurface.projection_smul Γ (classDeck Γ c) _

omit [DiscreteTopology Γ] in
/-- The full physical buffer equals the single true half-open period
strip, not a chosen local angular branch. -/
theorem class_buffer_eq_period_image (c:Classes.Primitive Γ):
    classBufferedRegion Γ c=actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)) ''
      ({r:ℝ|oldFermiDensity (translationLength (classDeck Γ c)) r≤6*collarB} ×ˢ Ico (0:ℝ) 1):=by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    refine ⟨(p.1,Int.fract p.2),⟨hp,Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
    have h:=(class_buffer_period_one Γ c p.1).sub_int_mul_eq (x:=p.2) (Int.floor p.2)
    simpa only [Int.fract,mul_one] using h
  · exact Set.image_mono (fun _ h=>h.1)

omit [DiscreteTopology Γ] in
/-- The SAME closed buffer is compact. The argument uses all actual
periodic points and the genuine standard-width bound, not properness of a
new arbitrary metric or a presumed finite family of compact patches. -/
theorem class_buffer_compact (c:Classes.Primitive Γ) (hc:Classes.length Γ c≤collarDelta):
    IsCompact (classBufferedRegion Γ c):=by
  let ell:=translationLength (classDeck Γ c)
  let R:=Real.arsinh (1/Real.sinh (ell/2))
  let S: Set ℝ:={r|oldFermiDensity ell r≤6*collarB}
  have hSclosed:IsClosed S:=
    isClosed_le (continuous_const.mul Real.continuous_cosh) continuous_const
  have hSsub:S⊆Icc (-R) R:=by
    intro r hr
    have h:=buffer_inside_standard_width ell r
      (translationLength_pos _ (classDeck_hyperbolic Γ c))
      (by dsimp only [ell];rw [classDeck_length Γ c];exact hc.trans collarDelta_lt_half.le) hr
    exact ⟨h.1.le,h.2.le⟩
  have hS:IsCompact S:=isCompact_Icc.of_isClosed_subset hSclosed hSsub
  have heq:classBufferedRegion Γ c=actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c)) ell '' (S ×ˢ Icc (0:ℝ) 1):=by
    rw [class_buffer_eq_period_image Γ c]
    apply Set.Subset.antisymm
    · exact Set.image_mono (Set.prod_mono Subset.rfl Ico_subset_Icc_self)
    · rintro _ ⟨p,hp,rfl⟩
      by_cases hp1:p.2<1
      · exact ⟨p,⟨hp.1,hp.2.1,hp1⟩,rfl⟩
      have hpone:p.2=1:=le_antisymm hp.2.2 (le_of_not_gt hp1)
      refine ⟨(p.1,0),⟨hp.1,le_rfl,by norm_num⟩,?_⟩
      have h:=(class_buffer_period_one Γ c p.1) 0
      simp only [zero_add] at h
      have hp: p=(p.1,1):=Prod.ext rfl hpone
      rw [hp]
      exact h.symm
  rw [heq]
  exact (hS.prod isCompact_Icc).image
    (actual_fermi_map_continuous Γ (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c)) ell)
end WP.V5.Spectral.ShortCollarSelection
