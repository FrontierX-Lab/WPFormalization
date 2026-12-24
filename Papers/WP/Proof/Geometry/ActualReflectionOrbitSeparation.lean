import Papers.WP.Proof.Geometry.ActualReflectionGeneratedNormalForm
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

lemma wallWord_isometry (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
    (w : List (BoundaryWall C)) : Isometry (fun x : ℍ => wallWord C o ho w • x) := by
  induction w with
  | nil =>
    simpa only [wallWord, List.map_nil, List.prod_nil, one_smul, id_eq] using!
      (isometry_id : Isometry (id : ℍ → ℍ))
  | cons i w ih =>
    have hr : Isometry (fun x : ℍ => wallReflection C o ho i • x) := by
      simpa only [wallReflection, reflectionLift_action] using
        (frameReflection (wallFrame C o ho i)).isometry
    simpa only [wallWord, List.map_cons, List.prod_cons, mul_smul, Function.comp_def] using!
      hr.comp ih

/-- The whole genuine subgroup acts by the actual original hyperbolic isometries. -/
theorem wallGenerated_isometric (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hi : Invariant Γ C)
    (hconv : GeodesicallyConvex C) (o : ℍ) (ho : o ∈ interior C) :
    IsIsometricSMul (wallGeneratedGroup Γ C o ho) ℍ := by
  constructor
  intro A
  obtain ⟨w, γ, _hw, he⟩ := wallGenerated_normal_form Γ C hi hconv o ho A.val A.property
  change Isometry (fun x : ℍ => (A : GL (Fin 2) ℝ) • x)
  rw [he]
  have hh := (wallWord_isometry C o ho w).comp (isometry_smul ℍ (γ : SL(2, ℝ)))
  simpa only [mul_smul, Function.comp_def, MulAction.compHom_smul_def] using! hh

/-- Old proper discontinuity and old freeness give a genuine uniform displacement gap at o. -/
lemma old_stabilizer_displacement_gap (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) :
    ∃ r > 0, ∀ γ : Γ, γ ≠ 1 → r ≤ dist o ((γ : SL(2, ℝ)) • o) := by
  obtain ⟨U, hU, hsep⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Γ o
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r, hr, ?_⟩
  intro γ hγ
  by_contra hn
  have hγo : (γ : SL(2, ℝ)) • o ∈ U := hball (by
    change dist ((γ : SL(2, ℝ)) • o) o < r
    rw [dist_comm]
    exact lt_of_not_ge hn)
  have hfix := hsep γ ⟨γ • o, ⟨o, mem_of_mem_nhds hU, rfl⟩, hγo⟩
  exact hγ (IsCancelSMul.eq_one_of_smul hfix)

/-- The SAME original interior point separates ALL genuine generated-group elements uniformly. -/
theorem wallGenerated_uniform_gap (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) :
    ∃ ε > 0, ∀ A : wallGeneratedGroup Γ C o ho, A ≠ 1 →
      ε ≤ dist o ((A : GL (Fin 2) ℝ) • o) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o ho
  obtain ⟨s, hs, hsep⟩ := old_stabilizer_displacement_gap Γ o
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro A hA
  obtain ⟨w, γ, hw, he⟩ := wallGenerated_normal_form Γ C hi hconv o ho A.val A.property
  cases w with
  | nil =>
    have hγ : γ ≠ 1 := by
      intro hγ
      apply hA
      apply Subtype.ext
      simpa only [hγ, wallWord, List.map_nil, List.prod_nil, Subgroup.coe_one,
        map_one, mul_one] using he
    have hh := (min_le_right r s).trans (hsep γ hγ)
    simpa only [he, wallWord, List.map_nil, List.prod_nil, one_mul,
      MulAction.compHom_smul_def] using! hh
  | cons i w =>
    have hnot := wallWord_not_mem_domain C hc hconv hgeo o ho i w hw
      ((γ : SL(2, ℝ)) • o) (invariant_interior_smul Γ C hi γ o ho)
    have hdist : r ≤ dist o ((A : GL (Fin 2) ℝ) • o) := by
      by_contra hn
      have hin : (A : GL (Fin 2) ℝ) • o ∈ interior C := hball (by
        change dist ((A : GL (Fin 2) ℝ) • o) o < r
        rw [dist_comm]
        exact lt_of_not_ge hn)
      apply hnot
      have hh := interior_subset hin
      simpa only [he, mul_smul, MulAction.compHom_smul_def] using! hh
    exact (min_le_left r s).trans hdist

/-- Distances between ANY two different points of the original base orbit have the same gap. -/
theorem wallGenerated_orbit_separation (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) :
    ∃ ε > 0, ∀ A B : wallGeneratedGroup Γ C o ho, A ≠ B →
      ε ≤ dist ((A : GL (Fin 2) ℝ) • o) ((B : GL (Fin 2) ℝ) • o) := by
  let : IsIsometricSMul (wallGeneratedGroup Γ C o ho) ℍ :=
    wallGenerated_isometric Γ C hi hconv o ho
  obtain ⟨ε, hε, hgap⟩ := wallGenerated_uniform_gap Γ C hi hc hconv hgeo o ho
  refine ⟨ε, hε, ?_⟩
  intro A B hne
  have hneAB : A⁻¹ * B ≠ 1 := by
    intro hh
    exact hne (eq_of_inv_mul_eq_one hh)
  have hd := hgap (A⁻¹ * B) hneAB
  have he : dist (A • o) (B • o) = dist o ((A⁻¹ * B) • o) := by
    rw [← (isometry_smul ℍ A⁻¹).dist_eq, inv_smul_smul, mul_smul]
  exact he.symm ▸ hd

lemma wallGenerated_orbit_injective (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) :
    Function.Injective (fun A : wallGeneratedGroup Γ C o ho => (A : GL (Fin 2) ℝ) • o) := by
  obtain ⟨ε, hε, hsep⟩ := wallGenerated_orbit_separation Γ C hi hc hconv hgeo o ho
  intro A B he
  change (A : GL (Fin 2) ℝ) • o = (B : GL (Fin 2) ℝ) • o at he
  by_contra hne
  have hh := hsep A B hne
  rw [he, dist_self] at hh
  exact hε.not_ge hh

/-- Discreteness is in the actual inherited GL topology, using the real continuous GL action. -/
theorem wallGenerated_discrete (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) : DiscreteTopology (wallGeneratedGroup Γ C o ho) := by
  obtain ⟨ε, hε, hgap⟩ := wallGenerated_uniform_gap Γ C hi hc hconv hgeo o ho
  have he : ({1} : Set (wallGeneratedGroup Γ C o ho)) =
      (fun A : wallGeneratedGroup Γ C o ho => (A : GL (Fin 2) ℝ) • o) ⁻¹' ball o ε := by
    ext A
    constructor
    · intro hA
      rw [Set.mem_singleton_iff] at hA
      simp only [hA, Subgroup.coe_one, one_smul, mem_preimage]
      exact mem_ball_self hε
    · intro hA
      rw [Set.mem_singleton_iff]
      by_contra hn
      have hh := hgap A hn
      exact hh.not_gt (by simpa only [mem_preimage, mem_ball, dist_comm] using hA)
  apply discreteTopology_of_isOpen_singleton_one
  rw [he]
  apply isOpen_ball.preimage
  fun_prop

end WP.Geometry.HyperbolicModel.ConvexDomain
