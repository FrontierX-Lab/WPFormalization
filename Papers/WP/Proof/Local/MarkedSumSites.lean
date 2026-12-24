import Papers.WP.Proof.Local.MarkedSumConvolution
import Papers.WP.Proof.Local.MarkedSpatialNormal

/-! Exact characteristic functions for each site, retaining joint sibling displacements. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

variable {J : Type} [Fintype J]

theorem site_char_scaled (b : J → ℝ) (p : J → List ℕ) (a : List ℕ)
    (m : ℕ × ℕ) (r : ℝ) :
    charFun (markedEdgeLaw b p a m) r =
      charFun (markedEdgeLaw (fun j => r * b j) p a m) 1 := by
  simp only [charFun_apply_real,markedEdgeLaw]
  rw [integral_map (measurable_pathFirstEdges _ _ _).aemeasurable (by fun_prop),
    integral_map (measurable_pathFirstEdges _ _ _).aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with v
  simp only [pathFirstEdges,mul_assoc,← Finset.mul_sum,Complex.ofReal_one,one_mul,
    Complex.ofReal_mul]

def siteMeasures (s : MarkedSpatialShape) (b : J → ℝ) (p : J → List ℕ) :=
  (s.sites []).map (markedSiteLaw b p)

theorem site_prob (s : MarkedSpatialShape) (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0)
    (b : J → ℝ) (p : J → List ℕ) :
    ∀ μ ∈ s.siteMeasures b p, IsProbabilityMeasure μ := by
  intro μ hμ
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hμ
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
  exact markedEdge_probability _ _ _ _ (s.site_positive [] hs i)

theorem site_characteristic (s : MarkedSpatialShape)
    (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0)
    (b : J → ℝ) (p : J → List ℕ) (r : ℝ) :
    charFun (SpatialSum.law (s.siteMeasures b p)) r =
      s.mean (markedPathTest (fun j => r * b j) p) [] := by
  rw [SpatialSum.law_char (s.site_prob hs _ _),s.mean_as_product,siteMeasures,List.map_map]
  simp only [Function.comp_def,markedSiteLaw,site_char_scaled b p]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
