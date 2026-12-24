import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveMatrixAction
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveChartOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedPolynomialRayScale

/-! The original matrix eigenline equation fixes the actual projective marked point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Matrix

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S ι : Type} [CommRing R] [CommRing S] [Algebra R S] (d : ℕ)

private abbrev G := weightedHomogeneousSubmodule R (fun _ : ι => d)
local instance weightedProjectiveMarkedPointGrading :
    GradedAlgebra (G (R := R) (ι := ι) d) :=
  weightedGradedAlgebra _ _
local notation "W" => G (R := R) (ι := ι) d
private abbrev r (i : ι) : MvPolynomial ι R := X i
private theorem x_mem (i : ι) : r (R := R) i ∈ W d :=
  isWeightedHomogeneous_X R (fun _ : ι => d) i

private theorem chartPoint_scale (hD : 0 < d) (v : ι → S) (c : S) (i : ι)
    (hv : IsUnit (aeval v (r (R := R) i)))
    (hcv : IsUnit (aeval (fun j => c * v j) (r (R := R) i))) :
    actualWeightedProjectiveChartPoint d (fun j => c * v j) hcv (x_mem d i) hD =
      actualWeightedProjectiveChartPoint d v hv (x_mem d i) hD := by
  let s := r (R := R) i
  let a := actualWeightedProjectiveChartEvaluation d (fun j => c * v j) s hcv
  let b := actualWeightedProjectiveChartEvaluation d v s hv
  have h : a = b := by
    apply RingHom.ext
    intro z
    obtain ⟨k, p, hp, rfl⟩ := Away.mk_surjective W (x_mem d i) z
    let y := Away.mk W (x_mem d i) k p hp
    change a y = b y
    have h₁ := actualWeightedProjectiveChartEvaluation_ratio_pow d (fun j => c * v j)
      hcv (x_mem d i) k hp
    have h₂ := actualWeightedProjectiveChartEvaluation_ratio_pow d v hv (x_mem d i) k hp
    have h₃ : aeval (fun j => c * v j) s = c * aeval v s := by
      simp only [s, r, aeval_X]
    apply (hcv.pow k).mul_left_inj.mp
    calc
      a y * (aeval (fun j => c * v j) s) ^ k = aeval (fun j => c * v j) p := h₁
      _ = c ^ k * aeval v p := actualWeightedPolynomial_aeval_scale hD k v c hp
      _ = b y * (aeval (fun j => c * v j) s) ^ k := by
        rw [← h₂, h₃, mul_pow]
        ac_rfl
  exact congrArg (fun f : Away W s →+* S => Spec.map (CommRingCat.ofHom f) ≫
    Proj.awayι W s (x_mem d i) hD) h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem aeval_matrix (M : Matrix ι ι R) (v : ι → S) :
    aeval (M.map (algebraMap R S) *ᵥ v) =
      (aeval v).comp (actualProjectiveMatrixSubstitution M) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [aeval_X, AlgHom.comp_apply, actualProjectiveMatrixSubstitution_X,
    actualProjectiveMatrixLinearForm, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum,
    map_mul, aeval_C]

/-- The original matrix action sends an actual chart point to the actual chart
point of its multiplied vector, even if the chart coordinate changes. -/
theorem actualWeightedProjectiveMatrixIso_chartPoint (hD : 0 < d) (M N : Matrix ι ι R)
    (hMN : M * N = 1) (hNM : N * M = 1) (v : ι → S) (i j : ι)
    (hi : IsUnit (aeval v (r (R := R) i)))
    (hj : IsUnit (aeval (M.map (algebraMap R S) *ᵥ v) (r (R := R) j))) :
    actualWeightedProjectiveChartPoint d v hi (x_mem d i) hD ≫
        (actualWeightedProjectiveMatrixIso d M N hMN hNM).hom =
      actualWeightedProjectiveChartPoint d (M.map (algebraMap R S) *ᵥ v) hj (x_mem d j) hD := by
  let f := actualWeightedProjectiveMatrixGradedMap d M
  let w := M.map (algebraMap R S) *ᵥ v
  have hEval (p : MvPolynomial ι R) : aeval w p = aeval v (f p) :=
    DFunLike.congr_fun (aeval_matrix M v) p
  have hUnit : IsUnit (aeval v (f (r (R := R) j))) := hEval _ ▸ hj
  obtain ⟨h, ha⟩ := actualWeightedProjectiveMatrixIso_hom_eq_ProjMap d M N hMN hNM
  rw [ha]
  have hOverlap := actualWeightedProjectiveChartPoint_overlap d v (x_mem d i)
    (f.map_mem (x_mem d j)) hD hD hi hUnit
  rw [hOverlap]
  exact actualWeightedProjectiveChartPoint_comp_map d f h v w hEval
    (x_mem d j) hD hUnit hj

/-- An invertible actual matrix fixing a line by a unit fixes the actual
projective point of its normalized vector over the same arbitrary test ring. -/
theorem actualWeightedProjectiveMatrixIso_fixes_point (hD : 0 < d) (M N : Matrix ι ι R)
    (hMN : M * N = 1) (hNM : N * M = 1)
    (v : ι → S) (c : S) (hc : IsUnit c)
    (hRay : M.map (algebraMap R S) *ᵥ v = fun i => c * v i)
    (i : ι) (hv : IsUnit (aeval v (r (R := R) i))) :
    actualWeightedProjectiveChartPoint d v hv (x_mem d i) hD ≫
        (actualWeightedProjectiveMatrixIso d M N hMN hNM).hom =
      actualWeightedProjectiveChartPoint d v hv (x_mem d i) hD := by
  let f := actualWeightedProjectiveMatrixGradedMap d M
  let s := r (R := R) i
  let v' := fun i => c * v i
  have hEval (p : MvPolynomial ι R) : aeval v' p = aeval v (f p) := by
    have h := DFunLike.congr_fun (aeval_matrix M v) p
    rwa [hRay] at h
  have hUnit' : IsUnit (aeval v' s) := by
    simp only [s, r, aeval_X, v']
    exact hc.mul (by simpa only [r, aeval_X] using hv)
  have hUnit : IsUnit (aeval v (f s)) := hEval s ▸ hUnit'
  obtain ⟨h, ha⟩ := actualWeightedProjectiveMatrixIso_hom_eq_ProjMap d M N hMN hNM
  have hOverlap := actualWeightedProjectiveChartPoint_overlap d v (x_mem d i)
    (f.map_mem (x_mem d i)) hD hD hv hUnit
  calc
    _ = actualWeightedProjectiveChartPoint d v hUnit (f.map_mem (x_mem d i)) hD ≫
        (actualWeightedProjectiveMatrixIso d M N hMN hNM).hom := congrArg (· ≫ _) hOverlap
    _ = actualWeightedProjectiveChartPoint d v' hUnit' (x_mem d i) hD := by
      rw [ha]
      exact actualWeightedProjectiveChartPoint_comp_map d f h v v' hEval
        (x_mem d i) hD hUnit hUnit'
    _ = _ := chartPoint_scale d hD v c i hv hUnit'

end WP.AlgebraicGeometry.MarkedCurves
