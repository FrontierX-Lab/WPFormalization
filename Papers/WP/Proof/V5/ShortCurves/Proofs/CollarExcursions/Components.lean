import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarExcursions.LocalArc

noncomputable section
universe u v
namespace WP.V5.Stage1.CollarExcursions
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set Metric

/-- The actual maximal connected parameter excursion in the metric tube. -/
def excursion (B : BorderedGeometry.{u,v}) (α β : B.curves.Primitive) (w s : ℝ) : Set ℝ :=
  connectedComponentIn (tubeParameters B α β w) s

lemma excursion_isOpen (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) (w s : ℝ) : IsOpen (excursion B α β w s) :=
  (tubeParameters_isOpen B α β w).connectedComponentIn

lemma excursion_subset_tube (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) (w s : ℝ) :
    excursion B α β w s ⊆ tubeParameters B α β w :=
  connectedComponentIn_subset _ _

lemma central_arc_subset_excursion (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) (w : ℝ) (hw : 0 < w) (s : ℝ)
    (hs : curveParam B β s ∈ B.curves.trace α) :
    Ioo (s-w) (s+w) ⊆ excursion B α β w s :=
  isPreconnected_Ioo.subset_connectedComponentIn
    ⟨by linarith,by linarith⟩ (central_arc_in_tube B α β w s hs)

lemma crossing_mem_excursion (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) (w : ℝ) (hw : 0 < w) (s : ℝ)
    (hs : curveParam B β s ∈ B.curves.trace α) : s ∈ excursion B α β w s :=
  central_arc_subset_excursion B α β w hw s hs ⟨by linarith,by linarith⟩

lemma excursion_between_parameters (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) (w s a b : ℝ)
    (ha : a ∈ excursion B α β w s) (hb : b ∈ excursion B α β w s) :
    Icc a b ⊆ excursion B α β w s :=
  isPreconnected_connectedComponentIn.Icc_subset ha hb

/-- Literal identification with the original standard metric core collar.
Embeddedness of that collar is a separate geometric theorem, not a field here. -/
lemma standard_tube_parameters_eq (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) :
    tubeParameters B α β (Real.arsinh (1/Real.sinh (B.curves.length α/2))) =
      (curveParam B β) ⁻¹' coreCollar B.curves α := rfl

end WP.V5.Stage1.CollarExcursions
