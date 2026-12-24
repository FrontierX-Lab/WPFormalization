import Papers.WP.Proof.Local.MarkedSpatialEvent

/-! Exact quadratic form of the physical conditional characteristic
function. Sibling terms are retained in both finite sums. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open OrdinarySpatialCylinder

theorem edge_product (u v : List ℕ) (z : Site)
    (hz : ordinaryMarkedOffspringWeight z.2 ≠ 0) :
    Integrable (fun x => edge u z x * edge v z x)
      (actualMarkedOrdinaryDisplacementLaw z.2) := by
  have hi (u : List ℕ) : MemLp (edge u z) 2 (actualMarkedOrdinaryDisplacementLaw z.2) := by
    apply (memLp_two_iff_integrable_sq ?_).mpr (edge_square u z hz)
    unfold edge
    cases peel u z.1 with
    | nil => simp only [ordinarySpatialFirstEdge]; exact aestronglyMeasurable_const
    | cons j p =>
      by_cases hj : j < z.2.1
      · simp only [ordinarySpatialFirstEdge,hj,dite_eq_left]
        exact (measurable_pi_apply _).aestronglyMeasurable
      · simp only [hj,ordinarySpatialFirstEdge,not_false_eq_true,dite_eq_right]
        exact aestronglyMeasurable_const
  exact (hi u).integrable_mul (hi v)

variable {J : Type} [Fintype J]

theorem linear_site (b : J → ℝ) (p : J → List ℕ) (z : Site) (x : Fin z.2.1 → ℝ) :
    pathFirstEdges b (markedPathTail p z.1) x = ∑ j, b j * edge (p j) z x := by
  simp only [pathFirstEdges,edge,peel_eq]

theorem site_variance (b : J → ℝ) (p : J → List ℕ) (z : Site)
    (hz : ordinaryMarkedOffspringWeight z.2 ≠ 0) :
    (∫ x, x^2 ∂markedSiteLaw b p z) =
      ∑ j, ∑ k, (b j * b k) * siteCov (p j) (p k) z := by
  let F (j k : J) (x : Fin z.2.1 → ℝ) := (b j * b k) * (edge (p j) z x * edge (p k) z x)
  have hI (j k : J) : Integrable (F j k) (actualMarkedOrdinaryDisplacementLaw z.2) :=
    (edge_product (p j) (p k) z hz).const_mul _
  have he (x : Fin z.2.1 → ℝ) :
      (pathFirstEdges b (markedPathTail p z.1) x)^2 = ∑ j, ∑ k, F j k x := by
    rw [linear_site b p z x,pow_two,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold F; ring
  rw [markedSiteLaw,markedEdgeLaw, integral_map (f := fun x : ℝ => x^2)
    (measurable_pathFirstEdges _ _ _).aemeasurable
    (measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable]
  simp only [he]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hI j k))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun k _ => hI j k)]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

def quadratic (b : J → ℝ) (C : J → J → ℝ) :=
  ∑ j, ∑ k, b j * b k * C j k

theorem sum_pathCov (s : MarkedSpatialShape) (u v : List ℕ) :
    s.pathCov u v =
      ∑ i : Fin (s.sites []).length, siteCov u v ((s.sites []).get i) := by
  rw [pathCov,← List.sum_ofFn]
  congr 1
  conv_lhs => rw [← List.ofFn_get (s.sites []), List.map_ofFn]
  rfl

theorem variance_quadratic (s : MarkedSpatialShape) (b : J → ℝ) (p : J → List ℕ)
    (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0) :
    (∑ i : Fin (s.sites []).length, (∫ x, x^2 ∂markedSiteLaw b p ((s.sites []).get i)) / 2) =
      quadratic b (fun j k => s.pathCov (p j) (p k)) / 2 := by
  rw [← Finset.sum_div]
  congr 1
  simp_rw [fun i => site_variance b p _ (s.site_positive [] hs i)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [sum_pathCov, Finset.mul_sum]

theorem quadratic_difference (b : J → ℝ) (C D : J → J → ℝ) (a : ℝ)
    (h : ∀ j k, |C j k - D j k| ≤ a) :
    |quadratic b C - quadratic b D| ≤ (∑ j, |b j|)^2 * a := by
  rw [quadratic,quadratic,← Finset.sum_sub_distrib,pow_two,Finset.sum_mul,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h j k) (by positivity)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
