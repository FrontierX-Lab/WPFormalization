import Papers.WP.Proof.Geometry.ActualSphereSimplePairs.Factorization

/-! The actual full labelled-cusp sum equals ONE coefficient of K2*K1*K1.
Unstable components vanish by the original series convention, not by deleting
or replacing any cusp allocation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
universe u v w z
namespace WP.V5.SphereSimple
open WP.External WP.V5.Local.CutSlot WP.V5.Stage1.BoundaryGraph WP.Critical
variable {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) {n : ℕ}

def pathSeries (x : Fin 2 → ℝ) (c : Fin 3) : PowerSeries ℝ :=
  boundarySeries P G 0 (physicalDegree c) (physicalLengths x c)

def histogramWeight (q : Fin n → Fin 3) (x : Fin 2 → ℝ) : ℝ :=
  ∏ c : Fin 3, ((cutCuspHistogram q c).factorial : ℝ)*
    PowerSeries.coeff (cutCuspHistogram q c) (pathSeries G x c)

theorem unstable_histogramWeight_zero (q : Fin n → Fin 3)
    (h : ¬∀ c, WP.Stable 0 ((pathCut q).boundaryCount c)) (x : Fin 2 → ℝ) :
    histogramWeight G q x=0 := by
  obtain ⟨c,hc⟩ := not_forall.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ c)
  have hn : ¬WP.Stable 0 (physicalDegree c+cutCuspHistogram q c) := by
    rw [←path_cusp_histogram,←path_boundaryCount]
    exact hc
  simp only [pathSeries,boundarySeries,PowerSeries.coeff_mk,boundaryCoefficient,
    ite_eq_right hn,mul_zero]

theorem stable_histogram_sum (x : Fin 2 → ℝ) :
    (∑ q : PathLabels n, histogramWeight G q.val x) =
      (n.factorial : ℝ)*PowerSeries.coeff n (∏ c : Fin 3, pathSeries G x c) := by
  have h := Fintype.sum_subtype_add_sum_subtype
    (fun q : Fin n → Fin 3 => ∀ c, WP.Stable 0 ((pathCut q).boundaryCount c))
    (fun q => histogramWeight G q x)
  have hz : (∑ q : {q : Fin n → Fin 3 // ¬∀ c, WP.Stable 0 ((pathCut q).boundaryCount c)},
      histogramWeight G q.val x)=0 :=
    Finset.sum_eq_zero (fun q _ => unstable_histogramWeight_zero G q.val q.property x)
  rw [hz,add_zero] at h
  exact h.trans (cutCuspLabels_series_coeff n 3 (pathSeries G x))

variable {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H)

theorem actual_sphere_two_edge_coefficient_kernel (x : Fin 2 → ℝ)
    (hx : ∀ e, 0 ≤ x e) :
    (∑ o : T.Orbit 0 n 2, (T.coefficient o).toReal*(T.cut o).volumeProduct G x) =
      (2*Real.pi^2)^(n-5)*(n.factorial : ℝ)*
        PowerSeries.coeff n (boundarySeries P G 0 2 x*
          boundarySeries P G 0 1 (fun _ => x 0)*boundarySeries P G 0 1 (fun _ => x 1)) := by
  rw [actual_sphere_two_edge_kernel_sum T x hx]
  have hf (q : PathLabels n) : (pathCut q.val).volumeProduct G x =
      (2*Real.pi^2)^(n-5)*histogramWeight G q.val x := by
    simpa only [histogramWeight,pathSeries,boundarySeries,PowerSeries.coeff_mk] using
      path_volumeProduct_coefficient q.val G q.property x hx
  simp_rw [hf]
  rw [←Finset.mul_sum,stable_histogram_sum]
  have hs : (∏ c : Fin 3, pathSeries G x c) = boundarySeries P G 0 2 x*
      boundarySeries P G 0 1 (fun _ => x 0)*boundarySeries P G 0 1 (fun _ => x 1) := by
    rw [Fin.prod_univ_three]
    rfl
  rw [hs]
  ring

end WP.V5.SphereSimple
