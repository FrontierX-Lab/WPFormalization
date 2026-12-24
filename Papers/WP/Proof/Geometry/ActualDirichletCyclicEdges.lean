import Papers.WP.Proof.Geometry.ExtremeConeCoefficients
import Papers.WP.Proof.Geometry.NormalizedEdgeForms

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.CyclicBoundary WP.Geometry.PlanarVertices WP.Geometry.PlanarRays
open WP.Geometry.CircularSectors

namespace WP.Geometry.HyperbolicDirichlet

/-- No actual extreme vertex can pass beyond the line joining actual cyclic neighbors.
A nonpositive basis coefficient contradicts endpoint extremeness; two positive coefficients
would place the offending vertex in the proved empty neighbor sector. -/
theorem cyclic_edge_nonpos_on_vertices (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (x : ℂ) (hx : x ∈ dirichletVertices Γ o F) :
    neighbourEdgeAffine (klein o) (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) x ≤ 0 := by
  let p := orderedDirichletVertex Γ o F hD
  let c := klein o
  let j := finRotate (dirichletVertices Γ o F).card i
  let u := (p j - c) / (p i - c)
  let v := (x - c) / (p i - c)
  let s := (v.re * u.im - v.im * u.re) / u.im
  let t := v.im / u.im
  have hu : 0 < u.im := cyclic_neighbour_ratio_im_pos Γ hf o F hD i
  have ha0 : p i - c ≠ 0 := ordered_vertex_ne_center Γ o F hD i
  have hb0 : p j - c ≠ 0 := ordered_vertex_ne_center Γ o F hD j
  have hc : c ∈ interior (fullKleinPolyhedron Γ o F) := klein_center_interior_full Γ o F hD
  have hae := orderedDirichletVertex_mem_extremePoints Γ o F hD i
  have hbe := orderedDirichletVertex_mem_extremePoints Γ o F hD j
  have hxe := (mem_dirichletVertices_iff Γ o F x).mp hx
  have hx0 : x - c ≠ 0 := sub_ne_zero.mpr (extreme_ne_interior_center _ c hc hxe)
  have hrep : x - c = s • (p i - c) + t • (p j - c) :=
    centre_basis_decomposition c (p i) (p j) x ha0 hu.ne'
  have hvalue : neighbourEdgeAffine c (p i) (p j) x = u.im * (s + t - 1) := by
    rw [neighbourEdgeAffine_apply, normalizedEdgeValue_coefficients _ _ hu.ne']
  by_contra! hpos
  have hsum : 1 < s + t := by
    have hh : 0 < u.im * (s + t - 1) := by simpa only [← hvalue] using hpos
    have hp := (mul_pos_iff_of_pos_left hu).mp hh
    linarith
  have hst := positive_coefficients_of_sum_gt_one _ (convex_fullKleinPolyhedron Γ o F)
    c hc hae hbe hxe.1 s t hrep hsum
  have hcone : x - c ∈ positiveCone (p i - c) (p j - c) := ⟨s, t, hst.1.le, hst.2.le, hrep⟩
  have hsector := (mem_properCircularSector_iff_positiveCone _ _ _ ha0 hx0 hu).mpr hcone
  have hcircle := (properSector_iff_principalCircularInterval _ _ _ ha0 hb0 hx0 hu).mp hsector
  have hxRange : x ∈ Set.range p := by rw [orderedDirichletVertex_range]; exact hx
  obtain ⟨r, hr⟩ := hxRange
  have hbetween : if (p i - c).arg ≤ (p j - c).arg then
      (p i - c).arg ≤ (p r - c).arg ∧ (p r - c).arg ≤ (p j - c).arg
      else (p i - c).arg ≤ (p r - c).arg ∨ (p r - c).arg ≤ (p j - c).arg := by
    change (if _ then _ else _) at hcircle
    rw [← hr] at hcircle
    exact hcircle
  have hend := next_circular_interval_endpoints
    (by have := three_le_dirichletVertices_card Γ hf o F hD; omega)
    (fun r => (p r - c).arg) (orderedDirichletVertex_arg_strictMono Γ o F hD) i r hbetween
  have hcoord : v = s • (1 : ℂ) + t • u := coordinate_decomposition u v hu.ne'
  have hre : v.re = s + t * u.re := by
    simpa only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
      using congrArg Complex.re hcoord
  have him : v.im = t * u.im := by
    simpa only [Complex.add_im, Complex.smul_im, Complex.one_im, smul_eq_mul, mul_zero, zero_add]
      using congrArg Complex.im hcoord
  rcases hend with hend | hend
  · have hxEq : x = p i := by rw [← hr, hend]
    have hv : v = 1 := by dsimp only [v]; rw [hxEq, div_self ha0]
    rw [hv, Complex.one_im] at him
    exact (mul_pos hst.2 hu).ne' him.symm
  · have hxEq : x = p j := by rw [← hr, hend]
    have hv : v = u := by dsimp only [v, u]; rw [hxEq]
    rw [hv] at hre him
    have htone : t = 1 := by nlinarith
    rw [htone, one_mul] at hre
    linarith [hst.1]

/-- The actual whole PF lies in the genuine halfplane of each actual cyclic neighbor chord,
using the already-proved exact finite vertex hull. -/
theorem cyclic_edge_nonpos_on_full_polyhedron (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (x : ℂ) (hx : x ∈ fullKleinPolyhedron Γ o F) :
    neighbourEdgeAffine (klein o) (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) x ≤ 0 := by
  let f := neighbourEdgeAffine (klein o) (orderedDirichletVertex Γ o F hD i)
    (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))
  have hsub : (dirichletVertices Γ o F : Set ℂ) ⊆ {z | f z ≤ 0} :=
    fun z hz => cyclic_edge_nonpos_on_vertices Γ hf o F hD i z hz
  have hconv : Convex ℝ {z | f z ≤ 0} := Convex.affine_preimage f.toAffineMap (convex_Iic 0)
  have hh := convexHull_min hsub hconv
  rw [convexHull_dirichletVertices Γ hf o F hD] at hh
  exact hh hx

/-- Every original sorted cyclic neighbor chord is a genuine supporting frontier segment,
including the closing chord and every retained ideal endpoint. -/
theorem cyclic_neighbour_chord_subset_frontier (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    segment ℝ (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) ⊆
      frontier (fullKleinPolyhedron Γ o F) := by
  let a := orderedDirichletVertex Γ o F hD i
  let b := orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)
  let f := neighbourEdgeAffine (klein o) a b
  have ha0 : a - klein o ≠ 0 := ordered_vertex_ne_center Γ o F hD i
  have hu : 0 < ((b - klein o) / (a - klein o)).im := cyclic_neighbour_ratio_im_pos Γ hf o F hD i
  have hlin : f.contLinear ≠ 0 := neighbourEdgeAffine_linear_ne_zero _ _ _ ha0 hu
  intro x hx
  have hxP : x ∈ fullKleinPolyhedron Γ o F := orderedDirichletVertex_chord_subset Γ o F hD i _ hx
  have hz : f x = 0 := by
    rcases hx with ⟨s, t, hs, ht, hst, rfl⟩
    rw [show f (s • a + t • b) = s • f a + t • f b from
      Convex.combo_affine_apply (f := f.toAffineMap) hst,
      neighbourEdgeAffine_left _ _ _ ha0, neighbourEdgeAffine_right]
    simp
  exact supporting_zero_mem_frontier _ f hlin
    (cyclic_edge_nonpos_on_full_polyhedron Γ hf o F hD i) hxP hz

/-- Full genuine boundary equality on the unchanged actual PF. -/
theorem frontier_eq_cyclic_neighbour_chords (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    frontier (fullKleinPolyhedron Γ o F) = ⋃ i : Fin (dirichletVertices Γ o F).card,
      segment ℝ (orderedDirichletVertex Γ o F hD i)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) := by
  apply Set.Subset.antisymm (frontier_subset_cyclic_neighbour_chords Γ hf o F hD)
  exact iUnion_subset fun i => cyclic_neighbour_chord_subset_frontier Γ hf o F hD i

end WP.Geometry.HyperbolicDirichlet
