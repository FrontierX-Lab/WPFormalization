import Papers.WP.Proof.V5.ShortCurves.Proofs.ConnectedCollar.Crossings
import Papers.WP.Proof.Critical.ShortConfigurationRecordingGrid

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ConnectedCollar
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set Metric
open WP.V5.Stage1.CollarExcursions
open WP.Critical.ShortConfiguration

lemma uniform_collar_width_pos (L : ℝ) (hL : 0 < L) :
    0 < Real.arsinh (1/Real.sinh (L/2)) :=
  Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos hL)))

lemma uniform_collar_width_le (B : BorderedGeometry.{u,v}) (α : B.curves.Primitive)
    (L : ℝ) (hαL : B.curves.length α ≤ L) :
    Real.arsinh (1/Real.sinh (L/2)) ≤
      Real.arsinh (1/Real.sinh (B.curves.length α/2)) := by
  apply Real.arsinh_le_arsinh.mpr
  apply one_div_le_one_div_of_le
    (Real.sinh_pos_iff.mpr (half_pos (B.curves.representative α).period_pos))
  apply Real.sinh_le_sinh.mpr
  change (B.curves.representative α).period ≤ L at hαL
  linarith

/-- Distinct actual crossing parameters are uniformly separated, with the
width depending only on the original fixed length cap L. -/
theorem crossing_parameters_separated (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (α β : B.curves.Primitive)
    (hsimple : SimpleTrace B α) (hne : α ≠ β) (L : ℝ) (hαL : B.curves.length α ≤ L)
    (s t : ℝ) (hs : curveParam B β s ∈ B.curves.trace α)
    (ht : curveParam B β t ∈ B.curves.trace α) (hst : s ≠ t) :
    Real.arsinh (1/Real.sinh (L/2)) ≤ |s-t| := by
  by_contra hnot
  have hbase : |t-s| < Real.arsinh (1/Real.sinh (L/2)) := by
    simpa only [abs_sub_comm] using not_le.mp hnot
  have habs : |t-s| < Real.arsinh (1/Real.sinh (B.curves.length α/2)) :=
    hbase.trans_le (uniform_collar_width_le B α L hαL)
  have hmem : t ∈ excursion B α β
      (Real.arsinh (1/Real.sinh (B.curves.length α/2))) s := by
    apply central_arc_subset_excursion B α β _ (source_standard_width_pos B α) s hs
    exact ⟨by linarith [(abs_lt.mp habs).1],by linarith [(abs_lt.mp habs).2]⟩
  exact hst (actual_excursion_one_crossing B hc α β hsimple hne s hs t hmem ht).symm

/-- Literal original beta period parameters that meet the actual alpha trace. -/
def crossingParameters (B : BorderedGeometry.{u,v}) (α β : B.curves.Primitive) : Set ℝ :=
  {t | t ∈ Ico 0 (B.curves.length β) ∧ curveParam B β t ∈ B.curves.trace α}

/-- An explicit finite uniform bound derived from the real crossing
separation; this is not a count supplied in the source geometry interface. -/
theorem crossing_parameters_finite_card_bound (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (α β : B.curves.Primitive)
    (hsimple : SimpleTrace B α) (hne : α ≠ β) (L : ℝ) (hL : 0 < L)
    (hαL : B.curves.length α ≤ L) (hβL : B.curves.length β ≤ L) :
    (crossingParameters B α β).Finite ∧
      Nat.card (crossingParameters B α β) ≤
        Nat.floor (L/Real.arsinh (1/Real.sinh (L/2)))+1 := by
  let w := Real.arsinh (1/Real.sinh (L/2))
  have hw : 0 < w := uniform_collar_width_pos L hL
  let code : crossingParameters B α β → Fin (Nat.floor (L/w)+1) := fun t =>
    ⟨Nat.floor (t.val/w),by
      have hh := Nat.floor_mono ((div_le_div_iff_of_pos_right hw).mpr
        (t.property.1.2.le.trans hβL))
      omega⟩
  have hi : Function.Injective code := by
    intro s t he
    apply Subtype.ext
    by_contra hst
    have hsep := crossing_parameters_separated B hc α β hsimple hne L hαL
      s.val t.val s.property.2 t.property.2 hst
    have hsmall := abs_sub_lt_of_floor_div_eq hw s.property.1.1 t.property.1.1
      (congrArg Fin.val he)
    exact (not_lt_of_ge hsep) hsmall
  let : Finite (crossingParameters B α β) := Finite.of_injective code hi
  refine ⟨Set.toFinite _,?_⟩
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective code hi

/-- The finite crossing-parameter image is exactly the original pairwise
trace intersection, preserving actual physical curves and multiplicity one. -/
lemma crossing_parameters_image (B : BorderedGeometry.{u,v}) (α β : B.curves.Primitive) :
    curveParam B β '' crossingParameters B α β = B.curves.trace α ∩ B.curves.trace β := by
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨ht.2,Set.mem_image_of_mem _ (mem_range_self t)⟩
  · intro hp
    obtain ⟨t,ht,he⟩ := trace_has_period_parameter B β p hp.2
    exact ⟨t,⟨ht,he ▸ hp.1⟩,he⟩

/-- The actual pair of original source traces has a finite uniform
intersection bound, independently of genus, cusps and the surface metric. -/
theorem actual_trace_intersection_finite_card_bound (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (α β : B.curves.Primitive)
    (hsimple : SimpleTrace B α) (hne : α ≠ β) (L : ℝ) (hL : 0 < L)
    (hαL : B.curves.length α ≤ L) (hβL : B.curves.length β ≤ L) :
    (B.curves.trace α ∩ B.curves.trace β).Finite ∧
      Nat.card {p : B.surface.Point // p ∈ B.curves.trace α ∩ B.curves.trace β} ≤
        Nat.floor (L/Real.arsinh (1/Real.sinh (L/2)))+1 := by
  obtain ⟨hf,hcard⟩ := crossing_parameters_finite_card_bound B hc α β hsimple hne L hL hαL hβL
  have himage := crossing_parameters_image B α β
  have hfinite : (B.curves.trace α ∩ B.curves.trace β).Finite :=
    himage ▸ hf.image (curveParam B β)
  let f : crossingParameters B α β → {p : B.surface.Point // p ∈ B.curves.trace α ∩ B.curves.trace β} :=
    fun t => ⟨curveParam B β t.val,by rw [←himage]; exact mem_image_of_mem _ t.property⟩
  have hsurj : Function.Surjective f := by
    intro p
    have hp : p.val ∈ curveParam B β '' crossingParameters B α β := by
      rw [himage]
      exact p.property
    obtain ⟨t,ht,he⟩ := hp
    exact ⟨⟨t,ht⟩,Subtype.ext he⟩
  let : Finite (crossingParameters B α β) := hf.to_subtype
  exact ⟨hfinite,(Nat.card_le_card_of_surjective f hsurj).trans hcard⟩

end WP.V5.Stage1.ConnectedCollar
