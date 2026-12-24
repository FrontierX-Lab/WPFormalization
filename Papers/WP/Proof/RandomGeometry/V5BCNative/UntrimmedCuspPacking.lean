import Papers.WP.Proof.Geometry.ActualUnitCuspDisplacement
import Papers.WP.Proof.Geometry.FiniteTriangleSLNormalization

/-! The untrimmed original metric has arbitrary cardinality packings,
using distinct length-one cusps. -/
noncomputable section
open Set Metric Function
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Brownian
open WP.Geometry WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicMargulis

private def verticalPoint (t : ℝ) : ℍ :=
  ⟨⟨0,Real.exp t⟩,Real.exp_pos t⟩

private theorem verticalPoint_dist (s t : ℝ) :
    dist (verticalPoint s) (verticalPoint t) = dist s t := by
  rw [UpperHalfPlane.dist_of_re_eq (show (verticalPoint s).re = (verticalPoint t).re from rfl)]
  change dist (Real.log (Real.exp s)) (Real.log (Real.exp t)) = dist s t
  rw [Real.log_exp, Real.log_exp]

private theorem upperHalfPlane_midpoint (p q : ℍ) :
    ∃ m : ℍ, dist p m = dist p q / 2 ∧ dist q m = dist p q / 2 := by
  obtain ⟨S, hp, hq⟩ := canonical_exists_pair_vertical p q
  let u := Real.log (S • p).im
  let v := Real.log (S • q).im
  have hu : S • p = verticalPoint u := by
    apply UpperHalfPlane.ext_re_im hp
    change (S • p).im = Real.exp (Real.log (S • p).im)
    exact (Real.exp_log (S • p).im_pos).symm
  have hv : S • q = verticalPoint v := by
    apply UpperHalfPlane.ext_re_im hq
    exact (Real.exp_log (S • q).im_pos).symm
  let m := S⁻¹ • verticalPoint ((u + v) / 2)
  have hm : S • m = verticalPoint ((u + v) / 2) := smul_inv_smul _ _
  refine ⟨m, ?_, ?_⟩
  · rw [← (isometry_smul ℍ S).dist_eq p m, ← (isometry_smul ℍ S).dist_eq p q, hu, hv, hm,
      verticalPoint_dist, verticalPoint_dist, Real.dist_eq, Real.dist_eq,
      show u - (u + v) / 2 = (u - v) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [← (isometry_smul ℍ S).dist_eq q m, ← (isometry_smul ℍ S).dist_eq p q, hu, hv, hm,
      verticalPoint_dist, verticalPoint_dist, Real.dist_eq, Real.dist_eq,
      show v - (u + v) / 2 = -(u - v) / 2 by ring,
      abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
private theorem quotient_midpoint_le (x y : OrbitSurface Γ) :
    ∃ m : OrbitSurface Γ, dist x m ≤ dist x y / 2 ∧ dist y m ≤ dist x y / 2 := by
  obtain ⟨p, rfl⟩ := OrbitSurface.projection_surjective Γ x
  obtain ⟨q, rfl⟩ := OrbitSurface.projection_surjective Γ y
  obtain ⟨a, ha⟩ := OrbitSurface.exists_dist_projection_eq Γ p q
  obtain ⟨m, hm₀, hm₁⟩ := upperHalfPlane_midpoint p (a • q)
  refine ⟨OrbitSurface.projection Γ m, ?_, ?_⟩
  · rw [ha, ← hm₀]
    exact OrbitSurface.dist_projection_le Γ p m
  · rw [ha, ← hm₁, ← OrbitSurface.projection_smul Γ a q]
    exact OrbitSurface.dist_projection_le Γ (a • q) m

/-- For any K distinct actual cusp classes, all sufficiently large radius-L balls
contain K points inside radius 3L/4, with all pairwise distances at least L.
The points on the original cusp axes go to logarithmic depth L/2. -/
theorem original_untrimmed_cusp_packing_for_distinct
    (o : OrbitSurface Γ) {K : ℕ} (c : Fin K ↪ ParabolicCuspClass Γ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ L : ℝ, 0 < L → 4 * a ≤ L →
      ∃ x : Fin K → OrbitSurface Γ,
        (∀ i, dist (x i) o ≤ 3 * L / 4) ∧
        (∀ i j, i ≠ j → L ≤ dist (x i) (x j)) := by
  classical
  choose g P hClass hFrame using fun i => exists_unit_cusp_class_frame Γ (c i)
  let U (i : Fin K) : Set (OrbitSurface Γ) :=
    OrbitSurface.projection Γ '' ((fun z : ℍ => P i • z) '' horoballStrip 1 1)
  let p (i : Fin K) (t : ℝ) := OrbitSurface.projection Γ (P i • verticalPoint t)
  let a := ∑ i : Fin K, dist (p i 0) o
  have ha : 0 ≤ a := Finset.sum_nonneg (fun _ _ => dist_nonneg)
  refine ⟨a, ha, ?_⟩
  intro L hL hLarge
  refine ⟨fun i => p i (L/2), ?_, ?_⟩
  · intro i
    have hi : dist (p i 0) o ≤ a := by
      unfold a
      exact Finset.single_le_sum (f := fun j : Fin K => dist (p j 0) o)
        (fun _ _ => dist_nonneg) (Finset.mem_univ i)
    have hv : dist (p i (L/2)) (p i 0) ≤ L/2 := by
      apply (OrbitSurface.dist_projection_le Γ _ _).trans
      rw [(isometry_smul ℍ (P i)).dist_eq, verticalPoint_dist, Real.dist_eq, sub_zero,
        abs_of_pos (half_pos hL)]
    linarith [dist_triangle (p i (L/2)) (p i 0) o]
  · intro i j hij
    have hdistinct : ¬ ∃ b : Γ, (g j).val = b * (g i).val * b⁻¹ ∨
        (g j).val = b * (g i).val⁻¹ * b⁻¹ := by
      intro hex
      have heq := (parabolicCuspClass_eq_iff Γ (g i) (g j)).mpr hex
      rw [hClass i, hClass j] at heq
      exact hij (c.injective heq)
    have hdis : Disjoint (U i) (U j) :=
      actual_distinct_unit_cusp_disjoint Γ (P i) (P j) _ _
        (g i).property (g j).property (hFrame i) (hFrame j) hdistinct
    by_contra! hd
    obtain ⟨m, hi, hj⟩ := quotient_midpoint_le Γ (p i (L/2)) (p j (L/2))
    have hin (k : Fin K) (hk : dist (p k (L/2)) m < L/2) : m ∈ U k := by
      by_contra hm
      have hh := actual_unit_cusp_log_height_le_dist_outside Γ (P k) (g k).val
        (hFrame k) (verticalPoint (L/2)) m hm
      change Real.log (Real.exp (L/2)) ≤ dist (p k (L/2)) m at hh
      rw [Real.log_exp] at hh
      exact (not_lt_of_ge hh) hk
    exact Set.disjoint_left.mp hdis (hin i (by linarith)) (hin j (by linarith))

/-- Infinite cusp count gives the actual untrimmed metric packing for every K. -/
theorem original_untrimmed_cusp_packing [Infinite (ParabolicCuspClass Γ)] (o : OrbitSurface Γ) (K : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ L : ℝ, 0 < L → 4 * a ≤ L →
      ∃ x : Fin K → OrbitSurface Γ,
        (∀ i, dist (x i) o ≤ 3 * L / 4) ∧
        (∀ i j, i ≠ j → L ≤ dist (x i) (x j)) :=
  original_untrimmed_cusp_packing_for_distinct Γ o
    ((⟨Fin.val, Fin.val_injective⟩ : Fin K ↪ ℕ).trans (Infinite.natEmbedding _))

end WP.V5.Brownian
