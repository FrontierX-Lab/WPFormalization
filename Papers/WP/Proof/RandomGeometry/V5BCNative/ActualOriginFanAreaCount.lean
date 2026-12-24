import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalTriangleArea

/-! A finite collection of actual projected roof triangles exhausting
the surface up to its seams has the exact original area count. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

/-- Actual projected ideal triangle interiors in a full finite fan each
contribute π to the original quotient area. -/
theorem actual_origin_projected_fan_area_card (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {ι : Type*} [Fintype ι]
    (Q : ι → SL(2, ℝ)) (a b : ι → ℝ) (hab : ∀ i, a i < b i) :
    let K (i : ι) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (Q i))
    let T (i : ι) : Set ℍ := {z | klein z ∈ interior (convexHull ℝ
      ({K i (finiteKleinIdeal (a i)),K i (finiteKleinIdeal (b i)),K i Complex.I} : Set ℂ))}
    let F (i : ι) := OrbitSurface.projection Γ '' T i
    (∀ i, InjOn (OrbitSurface.projection Γ) (T i)) →
    Pairwise (fun i j => Disjoint (F i) (F j)) →
    OrbitSurface.area Γ ((⋃ i, F i)ᶜ) = 0 →
    (OrbitSurface.area Γ univ).toReal = Real.pi * Fintype.card ι := by
  classical
  intro K T F hInj hDis hNull
  let μ := OrbitSurface.area Γ
  let U := ⋃ i, F i
  have hMeas (i : ι) : MeasurableSet (F i) := by
    have hT : IsOpen (T i) := isOpen_interior.preimage continuous_klein
    exact ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ hT).measurableSet
  have hArea (i : ι) : μ (F i) = ENNReal.ofReal Real.pi :=
    actual_origin_projected_ideal_triangle_area Γ (Q i) (a i) (b i) (hab i) (hInj i)
  have hU : μ U = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal Real.pi := by
    rw [show U = ⋃ i, F i from rfl,measure_iUnion hDis hMeas,tsum_fintype]
    simp [hArea]
  have hu : μ univ = μ U := by
    apply le_antisymm _ (measure_mono (subset_univ _))
    calc
      μ univ = μ (U ∪ Uᶜ) := by rw [union_compl_self]
      _ ≤ μ U + μ Uᶜ := measure_union_le _ _
      _ = μ U := by rw [show μ Uᶜ = 0 from hNull,add_zero]
  change (μ univ).toReal = _
  rw [hu,hU,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal Real.pi_pos.le,mul_comm]

/-- With the actual genus-zero area normalization, a complete physical
fan has two fewer ideal fan triangles than twice the retained cusp count. -/
theorem actual_origin_genus_zero_projected_fan_card (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 1 ≤ n) (Q : ι → SL(2, ℝ)) (a b : ι → ℝ) (hab : ∀ i, a i < b i)
    (hArea : (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 1)) :
    let K (i : ι) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (Q i))
    let T (i : ι) : Set ℍ := {z | klein z ∈ interior (convexHull ℝ
      ({K i (finiteKleinIdeal (a i)),K i (finiteKleinIdeal (b i)),K i Complex.I} : Set ℂ))}
    let F (i : ι) := OrbitSurface.projection Γ '' T i
    (∀ i, InjOn (OrbitSurface.projection Γ) (T i)) →
    Pairwise (fun i j => Disjoint (F i) (F j)) →
    OrbitSurface.area Γ ((⋃ i, F i)ᶜ) = 0 →
    Fintype.card ι = 2 * n - 2 := by
  intro K T F hInj hDis hNull
  have h := actual_origin_projected_fan_area_card Γ Q a b hab hInj hDis hNull
  rw [hArea] at h
  have hEq : (Fintype.card ι : ℝ) = 2 * (n : ℝ) - 2 := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    nlinarith only [h]
  have hNat : (2 : ℕ) ≤ 2 * n := by omega
  have hCast : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
    rw [Nat.cast_sub hNat,Nat.cast_mul]
    norm_num
  exact_mod_cast hEq.trans hCast.symm

end WP.V5.Brownian.BC
