import Papers.WP.Proof.V5.ShortCurves.Proofs.ConnectedCollar.Rigidity

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ConnectedCollar
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set Metric
open WP.V5.Stage1.CollarExcursions WP.V5.Stage1.NativeSeparation
open WP.Geometry.HyperbolicModel.Axial

/-- A lift of an actual alpha trace point lying in the original standard
alpha tube lies on the original alpha axis, by proved precise invariance. -/
lemma source_trace_lift_in_tube_mem_axis (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (α : B.curves.Primitive) (hsimple : SimpleTrace B α)
    (z : ℍ) (hz : infDist z (range (B.curves.representative α).axis) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2)))
    (htrace : B.surface.project z ∈ B.curves.trace α) :
    z ∈ range (B.curves.representative α).axis := by
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := htrace
  obtain ⟨η,hη⟩ := (B.surface.fibers _ ((B.curves.representative α).in_domain t)
    z (hc ▸ mem_univ _)).mp ht
  have hstart : infDist ((B.curves.representative α).axis t)
      (range (B.curves.representative α).axis) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2)) := by
    rw [infDist_zero_of_mem (mem_range_self t)]
    exact source_standard_width_pos B α
  obtain ⟨n,hn⟩ := source_simple_tube_identification_is_power B α hsimple η
    ((B.curves.representative α).axis t) hstart (by rw [hη]; exact hz)
  have hm := Set.mem_image_of_mem (fun q : ℍ => ((B.curves.representative α).deck^n).val q)
    (mem_range_self (f := (B.curves.representative α).axis) t)
  rw [original_axis_zpow_image B α n,←hn,hη] at hm
  exact hm

/-- Two distinct parameters of one actual complete beta lift on the actual
alpha axis force equality of the complete actual upstairs lines. -/
lemma source_axes_eq_of_two_points (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) (δ : B.surface.Γ) (s t : ℝ) (hne : s ≠ t)
    (hs : δ.val ((B.curves.representative β).axis s) ∈ range (B.curves.representative α).axis)
    (ht : δ.val ((B.curves.representative β).axis t) ∈ range (B.curves.representative α).axis) :
    range (fun u => δ.val ((B.curves.representative β).axis u))=
      range (B.curves.representative α).axis := by
  obtain ⟨P,Q,hrα,hrβ⟩ := source_axis_frames B α β δ
  obtain ⟨a,ha⟩ := hrβ ▸ mem_range_self s
  obtain ⟨b,hb⟩ := hrβ ▸ mem_range_self t
  have hab : a ≠ b := by
    intro he
    apply hne
    apply (B.curves.representative β).isometry.injective
    apply δ.val.injective
    exact ha.symm.trans ((congrArg (conjugateAxis Q) he).trans hb)
  have hsa : conjugateAxis Q a ∈ range (conjugateAxis P) := by rw [ha,←hrα]; exact hs
  have htb : conjugateAxis Q b ∈ range (conjugateAxis P) := by rw [hb,←hrα]; exact ht
  rw [hrβ,hrα]
  apply WP.Geometry.HyperbolicModel.ConvexDomain.geodesicLine_eq_of_subset
  exact WP.Geometry.HyperbolicModel.ConvexDomain.geodesicLine_subset_of_two_points Q P hab hsa htb

/-- Each genuine connected standard-collar excursion of a distinct original
complete primitive beta has at most one alpha crossing parameter. -/
theorem actual_excursion_one_crossing (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (α β : B.curves.Primitive)
    (hsimple : SimpleTrace B α) (hne : α ≠ β)
    (s : ℝ) (hs : curveParam B β s ∈ B.curves.trace α)
    (t : ℝ) (ht : t ∈ excursion B α β
      (Real.arsinh (1/Real.sinh (B.curves.length α/2))) s)
    (hcross : curveParam B β t ∈ B.curves.trace α) : t=s := by
  by_contra hts
  obtain ⟨δ,u,hδ,hstay⟩ := actual_excursion_fixed_lift B hc α β hsimple s hs
  have htm : δ.val ((B.curves.representative β).axis t) ∈
      range (B.curves.representative α).axis := by
    apply source_trace_lift_in_tube_mem_axis B hc α hsimple _ (hstay t ht)
    rw [source_project_deck_eq B.surface hc δ]
    exact hcross
  have hsm : δ.val ((B.curves.representative β).axis s) ∈
      range (B.curves.representative α).axis := hδ.symm ▸ mem_range_self u
  exact hne (primitive_class_eq_of_axis_subset B α β hsimple δ
    (source_axes_eq_of_two_points B α β δ t s hts htm hsm).subset)

end WP.V5.Stage1.ConnectedCollar
