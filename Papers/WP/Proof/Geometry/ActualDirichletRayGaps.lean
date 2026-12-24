import Papers.WP.Proof.Geometry.CompactRayBoundary
import Papers.WP.Proof.Geometry.FiniteHullHalfplanes
import Papers.WP.Proof.Geometry.CyclicIntervalHalfplanes

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Real
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.PlanarRays WP.Geometry.PlanarVertices WP.Geometry.CircularSectors

namespace WP.Geometry.HyperbolicDirichlet

theorem ordered_vertex_ne_center (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    orderedDirichletVertex Γ o F hD i - klein o ≠ 0 :=
  sub_ne_zero.mpr (extreme_ne_interior_center _ (klein o)
    (klein_center_interior_full Γ o F hD) (orderedDirichletVertex_mem_extremePoints Γ o F hD i))

/-- Every actual nonzero center direction reaches a true attained frontier point of the
same whole-plane PF, with a maximum parameter proved from actual compactness. -/
theorem exists_actual_dirichlet_ray_frontier (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (w : ℂ) (hw : w ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ klein o + r • w ∈ frontier (fullKleinPolyhedron Γ o F) ∧
      ∀ t : ℝ, klein o + t • w ∈ fullKleinPolyhedron Γ o F → t ≤ r :=
  exists_positive_ray_frontier _ (isCompact_fullKleinPolyhedron Γ hf o F hD) (klein o)
    (klein_center_interior_full Γ o F hD) w hw

/-- The actual cyclic angular gaps are proper positive gaps below π.  A contrary gap would
put every original V in one closed halfplane through the true hull interior center. -/
theorem cyclic_neighbour_ratio_im_pos (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    0 < ((orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i) - klein o) /
      (orderedDirichletVertex Γ o F hD i - klein o)).im := by
  let p := orderedDirichletVertex Γ o F hD
  let c := klein o
  let j := finRotate (dirichletVertices Γ o F).card i
  have ha0 : p i - c ≠ 0 := ordered_vertex_ne_center Γ o F hD i
  have hb0 : p j - c ≠ 0 := ordered_vertex_ne_center Γ o F hD j
  have hij : i ≠ j := by
    intro he
    exact orderedDirichletVertex_adjacent_ne Γ hf o F hD i (congrArg p he)
  have hk : StrictMono (fun r => (p r - c).arg) := orderedDirichletVertex_arg_strictMono Γ o F hD
  have hargs : (p i - c).arg ≠ (p j - c).arg := hk.injective.ne hij
  by_contra! hn
  have hrevIm : 0 ≤ ((p i - c) / (p j - c)).im := by
    have he : (p i - c) / (p j - c) = ((p j - c) / (p i - c))⁻¹ := by rw [inv_div]
    rw [he, Complex.inv_im]
    exact div_nonneg (neg_nonneg.mpr hn) (Complex.normSq_nonneg _)
  have hrevArg := arg_div_pos_of_im_nonneg (p i - c) (p j - c) ha0 hb0 hargs hrevIm
  obtain ⟨v, hv, hvneg⟩ := exists_vertex_rotated_im_neg (dirichletVertices Γ o F) c
    (klein_center_interior_vertex_hull Γ hf o F hD) (p j - c) hb0
  have hvRange : v ∈ Set.range p := by
    rw [orderedDirichletVertex_range]
    exact hv
  obtain ⟨r, hr⟩ := hvRange
  have hv0 : v - c ≠ 0 := by rw [← hr]; exact ordered_vertex_ne_center Γ o F hD r
  have hgap : v - c ∈ principalCircularInterval (p i - c) (p j - c) →
      (v - c).arg = (p i - c).arg ∨ (v - c).arg = (p j - c).arg := by
    intro hsector
    have hm : if (p i - c).arg ≤ (p j - c).arg then
        (p i - c).arg ≤ (p r - c).arg ∧ (p r - c).arg ≤ (p j - c).arg
        else (p i - c).arg ≤ (p r - c).arg ∨ (p r - c).arg ≤ (p j - c).arg := by
      change (if _ then _ else _) at hsector
      rw [← hr] at hsector
      exact hsector
    have he := next_circular_interval_endpoints
      (by have := three_le_dirichletVertices_card Γ hf o F hD; omega)
      (fun r => (p r - c).arg) hk i r hm
    rcases he with he | he
    · left; rw [← hr, he]
    · right; rw [← hr, he]
  have hreverse := reverse_interval_of_forward_exclusion (p i - c) (p j - c) (v - c) hargs hgap
  have hsector := (weakSector_iff_principal_of_arg_pos (p j - c) (p i - c) (v - c)
    hb0 ha0 hv0 hrevArg).mpr hreverse
  exact hvneg.not_ge (Complex.arg_nonneg_iff.mp hsector.1)

theorem cyclic_neighbour_gap_pos_lt_pi (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    0 < ((orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i) - klein o) /
      (orderedDirichletVertex Γ o F hD i - klein o)).arg ∧
      ((orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i) - klein o) /
        (orderedDirichletVertex Γ o F hD i - klein o)).arg < π := by
  have hi := cyclic_neighbour_ratio_im_pos Γ hf o F hD i
  refine ⟨?_, Complex.arg_lt_pi_iff.mpr (Or.inr hi.ne')⟩
  have hp := Complex.arg_nonneg_iff.mpr hi.le
  apply lt_of_le_of_ne hp
  intro hz
  have hh := (Complex.arg_eq_zero_iff.mp hz.symm).2
  linarith

/-- Actual original-group producer of true ray/frontier existence and all cyclic gap bounds.
The reverse inclusion of neighbor chords in the frontier remains a subsequent target. -/
theorem exists_actual_dirichlet_ray_and_gaps (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        (∀ w : ℂ, w ≠ 0 → ∃ r : ℝ, 0 < r ∧
          klein o + r • w ∈ frontier (fullKleinPolyhedron Γ o F)) ∧
        ∀ i : Fin (dirichletVertices Γ o F).card,
          0 < ((orderedDirichletVertex Γ o F hD
            (finRotate (dirichletVertices Γ o F).card i) - klein o) /
            (orderedDirichletVertex Γ o F hD i - klein o)).arg ∧
          ((orderedDirichletVertex Γ o F hD
            (finRotate (dirichletVertices Γ o F).card i) - klein o) /
            (orderedDirichletVertex Γ o F hD i - klein o)).arg < π := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  refine ⟨o, ho, F, hD, ?_, cyclic_neighbour_gap_pos_lt_pi Γ hf o F hD⟩
  intro w hw
  obtain ⟨r, hr, hfront, _⟩ := exists_actual_dirichlet_ray_frontier Γ hf o F hD w hw
  exact ⟨r, hr, hfront⟩

end WP.Geometry.HyperbolicDirichlet
