import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.WholeGraph

noncomputable section
set_option autoImplicit false
open Set Finset Matrix
namespace WP.V5.Spectral.NetLowCount
open WP.V5.CoefficientsVolume.GraphCycleLowCount WP.Task2.CoefficientsWindows

/-- Arbitrary finite actual vertex types need no artificial numbering or
second graph. This is the same proven projection argument and canonical
contour theorem, with the unique zero mode removed. -/
theorem subspace_positive_dim_actual_vertices
    {V : Type*} [Fintype V] [DecidableEq V]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (P : E →ₗ[ℝ] EuclideanSpace ℝ V) (hP : Function.Injective P) (u : ℝ) (hu : 0≤u)
    (hRayleigh : ∀ x : E,
      inner ℝ (P x) (Matrix.toEuclideanLin (G.lapMatrix ℝ) (P x)) ≤ u*‖P x‖^2) :
    ((Module.finrank ℝ E-1:ℕ):ℝ) ≤ 2*(Fintype.card V:ℝ)*Real.sqrt u := by
  classical
  let F := (lowProjection (G.isHermitian_lapMatrix ℝ) u).comp P
  have hker (x : E) (hx : F x=0) : x=0 := by
    by_contra hn
    have hPx : P x≠0 := fun hp => hn (hP (hp.trans (map_zero P).symm))
    have hzero (i : V) (hi : (G.isHermitian_lapMatrix ℝ).eigenvalues i≤u) :
        (G.isHermitian_lapMatrix ℝ).eigenvectorBasis.repr (P x) i=0 := congrFun hx ⟨i,hi⟩
    exact (not_lt_of_ge (hRayleigh x))
      (high_coordinates_energy_gt (G.isHermitian_lapMatrix ℝ) u (P x) hPx hzero)
  have hi : Function.Injective F := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub,hxy,sub_self]
  have hd := LinearMap.finrank_le_finrank_of_injective (f:=F) hi
  have hcount : Module.finrank ℝ E ≤
      (univ.filter (fun i : V => (G.isHermitian_lapMatrix ℝ).eigenvalues i≤u)).card := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_subtype] using hd
  rw [matrix_low_count_eq_positive_add_zero (G.posSemidef_lapMatrix ℝ) u hu,
    graph_zero_count_one G hG] at hcount
  have hpos : ((Module.finrank ℝ E-1:ℕ):ℝ) ≤
      (positiveMatrixEigenvalueCount (G.isHermitian_lapMatrix ℝ) u:ℝ) := by
    exact_mod_cast (show Module.finrank ℝ E-1 ≤
      positiveMatrixEigenvalueCount (G.isHermitian_lapMatrix ℝ) u by omega)
  apply hpos.trans
  by_cases hs : Subsingleton V
  · let := hs
    rw [graph_positive_count_subsingleton G hG u hu]
    simp only [Nat.cast_zero]
    positivity
  · let := not_subsingleton_iff_nontrivial.mp hs
    exact graph_positive_count_nontrivial G hG u hu

end WP.V5.Spectral.NetLowCount
