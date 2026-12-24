import Papers.WP.Proof.V5.ShortCurves.Proofs.NativeSeparation.ThreeAxes
import Papers.WP.Proof.V5.ShortCurves.Proofs.NativeSeparation.FrameSeparation
import Papers.WP.Proof.Geometry.SimpleCollarInvariance

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.NativeSeparation
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set Metric
open WP.Geometry.HyperbolicModel.Axial Classification
open WP.Geometry.HyperbolicCollar WP.V5.Stage1.CollarExcursions

lemma source_canonical_axis_width_separation (B : BorderedGeometry.{u,v})
    (α : B.curves.Primitive) (hsimple : SimpleTrace B α) (M : SL(2, ℝ))
    (hM : ∀ z : ℍ, (B.curves.representative α).deck.val z = M • z)
    (δ : B.surface.Γ) (N : SL(2, ℝ)) (hN : ∀ z : ℍ, δ.val z = N • z)
    (hnot : ¬ ∃ n : ℤ, δ=(B.curves.representative α).deck^n) (s t : ℝ) :
    2*Real.arsinh (1/Real.sinh (translationLength M/2)) ≤
      dist (hyperbolicAxis M (actual_primitive_matrix_hyperbolic B.surface B.curves α M hM) s)
        (N • hyperbolicAxis M (actual_primitive_matrix_hyperbolic B.surface B.curves α M hM) t) := by
  let Γ := sourceSLLift B.surface
  let : DiscreteTopology Γ := sourceSLLift_discrete B.surface
  let A : Γ := ⟨M,matrix_representation_mem_sourceSLLift B.surface _ M hM⟩
  let E : Γ := ⟨N,matrix_representation_mem_sourceSLLift B.surface δ N hN⟩
  let D : Γ := E*A*E⁻¹
  let hH := actual_primitive_matrix_hyperbolic B.surface B.curves α M hM
  obtain ⟨hd₀,hd₁,hd₂⟩ := source_simple_axis_three_disjoint B α hsimple M hM δ N hN hnot
  have htrace : Matrix.trace (D : SL(2, ℝ)).val = Matrix.trace M.val :=
    trace_conjugate M N
  have hD : 2 < |Matrix.trace (D : SL(2, ℝ)).val| := by rw [htrace]; exact hH
  have hL : translationLength (D : SL(2, ℝ)) = translationLength M :=
    translationLength_conjugate M N
  let g := fun t => N • hyperbolicAxis M hH t
  have hg : Isometry g := (isometry_smul ℍ N).comp (isometry_hyperbolicAxis M hH)
  have htrans (t : ℝ) : (D : SL(2, ℝ)) • g t = g (t+translationLength M) := by
    change (N*M*N⁻¹) • (N • hyperbolicAxis M hH t) = _
    simp only [mul_smul,inv_smul_smul]
    rw [hyperbolicAxis_translates]
  obtain ⟨r,hr⟩ := WP.Geometry.HyperbolicModel.FreeLoops.axes_eq_shift D g (hyperbolicAxis D hD)
    hg (isometry_hyperbolicAxis D hD) (translationLength M) (translationLength D)
    (translationLength_pos M hH) (translationLength_pos D hD) htrans (hyperbolicAxis_translates D hD)
  have hrange := range_eq_of_parameter_shift _ _ r hr
  have hrangeA := range_eq_of_parameter_shift
    (fun u => M • hyperbolicAxis D hD u) (fun u => M • g u) r
    (fun u => congrArg (fun z : ℍ => M • z) (hr u))
  have h₀ : Disjoint (range (hyperbolicAxis M hH)) (range (hyperbolicAxis D hD)) := by
    rw [hrange]
    exact hd₀
  have h₁ : Disjoint (range (hyperbolicAxis D hD))
      (range (fun u => M • hyperbolicAxis D hD u)) := by
    rw [hrange,hrangeA]
    exact hd₁
  have h := trace_gap_hyperbolic_axes_separation Γ (sourceSLLift_trace_gap B.surface)
    A D hH hD h₀ h₁ hd₂ s (t-r)
  rw [hL,hr,sub_add_cancel] at h
  simpa only [two_mul] using h

/-- Sharp collar separation uses the original source physical axis and period. -/
theorem source_physical_axis_width_separation (B : BorderedGeometry.{u,v})
    (α : B.curves.Primitive) (hsimple : SimpleTrace B α) (δ : B.surface.Γ)
    (hnot : ¬ ∃ n : ℤ, δ=(B.curves.representative α).deck^n) (s t : ℝ) :
    2*Real.arsinh (1/Real.sinh (B.curves.length α/2)) ≤
      dist ((B.curves.representative α).axis s) (δ.val ((B.curves.representative α).axis t)) := by
  obtain ⟨M,hM⟩ := B.surface.orientation_preserving (B.curves.representative α).deck
  obtain ⟨N,hN⟩ := B.surface.orientation_preserving δ
  let hH := actual_primitive_matrix_hyperbolic B.surface B.curves α M hM
  have hrange := source_axis_range_eq_hyperbolic B.surface B.curves α M hM
  have hs : (B.curves.representative α).axis s ∈ range (hyperbolicAxis M hH) := by
    rw [←hrange]
    exact mem_range_self s
  have ht : (B.curves.representative α).axis t ∈ range (hyperbolicAxis M hH) := by
    rw [←hrange]
    exact mem_range_self t
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := ht
  have h := source_canonical_axis_width_separation B α hsimple M hM δ N hN hnot u v
  rw [hu,hv,←hN] at h
  have hperiod := (actual_primitive_matrix_identification B.surface B.curves α M hM).1
  simpa only [hperiod] using h

/-- Precise invariance on the ORIGINAL standard upstairs tube: every actual
deck identification inside it belongs to the original primitive cyclic group. -/
theorem source_simple_tube_identification_is_power (B : BorderedGeometry.{u,v})
    (α : B.curves.Primitive) (hsimple : SimpleTrace B α) (δ : B.surface.Γ) (z : ℍ)
    (hz : infDist z (range (B.curves.representative α).axis) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2)))
    (hδz : infDist (δ.val z) (range (B.curves.representative α).axis) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2))) :
    ∃ n : ℤ, δ=(B.curves.representative α).deck^n := by
  by_contra hnot
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := (infDist_lt_iff (range_nonempty _)).mp hz
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := (infDist_lt_iff (range_nonempty _)).mp hδz
  have hsep := source_physical_axis_width_separation B α hsimple δ hnot t s
  have htri := dist_triangle ((B.curves.representative α).axis t) (δ.val z)
    (δ.val ((B.curves.representative α).axis s))
  rw [δ.val.isometry.dist_eq] at htri
  rw [dist_comm (δ.val z)] at ht
  linarith

end WP.V5.Stage1.NativeSeparation
