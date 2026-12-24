import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace WP.V5.Stage1.PositiveBuffer

/-- The literal complex Euclidean coordinate rectangle, with its ordinary
interior used as a buffer. No geometric regularity is an assumed field. -/
def closedRectangle (a b c d : ℝ) : Set ℂ :=
  Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c d)

theorem horizontal_edge_isometry (c : ℝ) :
    Isometry (fun t : ℝ => (t : ℂ)+(c : ℂ)*Complex.I) :=
  (isometry_add_right ((c : ℂ)*Complex.I)).comp Complex.isometry_ofReal

theorem vertical_edge_isometry (a : ℝ) :
    Isometry (fun t : ℝ => (a : ℂ)+(t : ℂ)*Complex.I) := by
  apply isometry_iff_dist_eq.mpr
  intro s t
  rw [dist_eq_norm, Real.dist_eq]
  have he : ((a : ℂ)+(s : ℂ)*Complex.I)-((a : ℂ)+(t : ℂ)*Complex.I) =
      ((s-t : ℝ) : ℂ)*Complex.I := by push_cast; ring
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem horizontal_edge_hausdorff_one_finite (a b c : ℝ) :
    (Measure.hausdorffMeasure 1 : Measure ℂ)
      ((fun t : ℝ => (t : ℂ)+(c : ℂ)*Complex.I) '' Icc a b) ≠ ⊤ := by
  rw [(horizontal_edge_isometry c).hausdorffMeasure_image (Or.inl (by norm_num)),
    hausdorffMeasure_real]
  exact isCompact_Icc.measure_lt_top.ne

theorem vertical_edge_hausdorff_one_finite (a c d : ℝ) :
    (Measure.hausdorffMeasure 1 : Measure ℂ)
      ((fun t : ℝ => (a : ℂ)+(t : ℂ)*Complex.I) '' Icc c d) ≠ ⊤ := by
  rw [(vertical_edge_isometry a).hausdorffMeasure_image (Or.inl (by norm_num)),
    hausdorffMeasure_real]
  exact isCompact_Icc.measure_lt_top.ne

theorem closedRectangle_mem (a b c d : ℝ) (z : ℂ) :
    z ∈ closedRectangle a b c d ↔ z.re ∈ Icc a b ∧ z.im ∈ Icc c d := by
  constructor
  · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
    exact ⟨hx,hy⟩
  · rintro ⟨hx,hy⟩
    refine ⟨(z.re,z.im), ⟨hx,hy⟩, ?_⟩
    apply Complex.ext <;> rfl

theorem closedRectangle_compact (a b c d : ℝ) : IsCompact (closedRectangle a b c d) :=
  (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

theorem horizontal_edge_image (a b c : ℝ) :
    Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ ({c} : Set ℝ)) =
      (fun t : ℝ => (t : ℂ)+(c : ℂ)*Complex.I) '' Icc a b := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    have he : y=c := hy
    subst y
    exact ⟨x,hx,by apply Complex.ext <;> simp⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(x,c),⟨hx,rfl⟩,by apply Complex.ext <;> simp⟩

theorem vertical_edge_image (a c d : ℝ) :
    Complex.equivRealProdCLM.symm '' (({a} : Set ℝ) ×ˢ Icc c d) =
      (fun t : ℝ => (a : ℂ)+(t : ℂ)*Complex.I) '' Icc c d := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    have he : x=a := hx
    subst x
    exact ⟨y,hy,by apply Complex.ext <;> simp⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(a,y),⟨rfl,hy⟩,by apply Complex.ext <;> simp⟩

/-- The original rectangle frontier has finite Euclidean H1, proved by
its four actual isometric edge images. -/
theorem closedRectangle_frontier_hausdorff_one_finite
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (Measure.hausdorffMeasure 1 : Measure ℂ) (frontier (closedRectangle a b c d)) ≠ ⊤ := by
  have he : frontier (closedRectangle a b c d) =
      Complex.equivRealProdCLM.symm ''
        ((Icc a b ×ˢ ({c,d} : Set ℝ)) ∪ (({a,b} : Set ℝ) ×ˢ Icc c d)) := by
    have hf := Complex.equivRealProdCLM.symm.toHomeomorph.image_frontier (Icc a b ×ˢ Icc c d)
    change Complex.equivRealProdCLM.symm '' frontier (Icc a b ×ˢ Icc c d) =
      frontier (Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c d)) at hf
    rw [closedRectangle, ← hf]
    simp only [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc hcd, frontier_Icc hab]
  have hU (A B : Set ℂ)
      (hA : (Measure.hausdorffMeasure 1 : Measure ℂ) A ≠ ⊤)
      (hB : (Measure.hausdorffMeasure 1 : Measure ℂ) B ≠ ⊤) :
      (Measure.hausdorffMeasure 1 : Measure ℂ) (A ∪ B) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA,hB⟩) (measure_union_le _ _)
  rw [he, image_union]
  apply hU
  · rw [show ({c,d} : Set ℝ) = {c} ∪ {d} by ext t; simp [or_comm],
      prod_union, image_union, horizontal_edge_image, horizontal_edge_image]
    exact hU _ _ (horizontal_edge_hausdorff_one_finite a b c)
      (horizontal_edge_hausdorff_one_finite a b d)
  · rw [show ({a,b} : Set ℝ) = {a} ∪ {b} by ext t; simp [or_comm],
      union_prod, image_union, vertical_edge_image, vertical_edge_image]
    exact hU _ _ (vertical_edge_hausdorff_one_finite a c d)
      (vertical_edge_hausdorff_one_finite b c d)

end WP.V5.Stage1.PositiveBuffer
