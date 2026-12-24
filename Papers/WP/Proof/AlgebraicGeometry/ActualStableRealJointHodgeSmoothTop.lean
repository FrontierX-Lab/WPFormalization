import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeWeightTop

/-! Smooth dependence of the top form on the weight differentials and on
the coordinates of its homogeneous exterior factor. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ}

private theorem multi_smooth {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : MultilinearMap ℝ (fun _ : Fin n => F) G)
    (w : E → Fin n → F) (hw : ∀ i, ContDiffAt ℝ ∞ (fun y => w y i) x) :
    ContDiffAt ℝ ∞ (fun y => L (w y)) x := by
  let b := Module.finBasis ℝ F
  let I := Fin (Module.finrank ℝ F)
  have h (y : E) : L (w y) =
      ∑ r : Fin n → I, (∏ i, b.coord (r i) (w y i)) • L (fun i => b (r i)) := by
    have he : w y = fun i => ∑ j, b.coord j (w y i) • b j :=
      funext fun i => (b.sum_repr _).symm
    conv_lhs => rw [he]
    rw [L.map_sum (fun i j => b.coord j (w y i) • b j)]
    apply Finset.sum_congr rfl
    intro r _
    exact L.map_smul_univ (fun i => b.coord (r i) (w y i)) (fun i => b (r i))
  simp_rw [h]
  apply ContDiffAt.sum
  intro r _
  refine ContDiffAt.smul (contDiffAt_prod (fun i _ => ?_)) contDiffAt_const
  exact (LinearMap.toContinuousLinearMap (b.coord (r i))).contDiff.contDiffAt.comp x (hw i)

private theorem smul_split {M : Type} [AddCommGroup M] [Module ℂ M] [Module ℝ M]
    [IsScalarTower ℝ ℂ M] (z : ℂ) (u : M) :
    z • u = z.re • u + z.im • (Complex.I • u) := by
  have h : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  conv_lhs => rw [← h]
  rw [add_smul, smul_assoc, smul_assoc, one_smul]

/-- It suffices to verify smoothness after arbitrary complex linear readings of
the exterior algebra. No topology on the exterior algebra is needed. -/
theorem realTop_smooth (c : ℂ) (w : E → Fin n → V →L[ℝ] ℝ)
    (hw : ∀ i, ContDiffAt ℝ ∞ (fun y => w y i) x)
    (T : E → ⋀[ℂ]^n (V →L[ℂ] ℂ))
    (hT : ∀ φ : Forms V →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun y => φ (T y)) x) :
    ContDiffAt ℝ ∞ (fun y => realTop c (w y) (T y)) x := by
  let b := Module.finBasis ℂ (⋀[ℂ]^n (V →L[ℂ] ℂ))
  have ht (j) : ContDiffAt ℝ ∞ (fun y => b.coord j (T y)) x := by
    obtain ⟨φ,hφ⟩ := LinearMap.exists_extend (b.coord j)
    rw [← hφ]
    exact hT φ
  have hu (t : ⋀[ℂ]^n (V →L[ℂ] ℂ)) :
      ContDiffAt ℝ ∞ (fun y => realTop c (w y) t) x :=
    multi_smooth (weightTop c t).toMultilinearMap w hw
  have hs (y : E) : realTop c (w y) (T y) =
      ∑ j, ((b.coord j (T y)).re • realTop c (w y) (b j) +
        (b.coord j (T y)).im • realTop c (w y) (Complex.I • b j)) := by
    conv_lhs => rw [← b.sum_repr (T y)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_split, map_add, map_smul, map_smul, Module.Basis.coord_apply]
  simp_rw [hs]
  apply ContDiffAt.sum
  intro j _
  exact ((Complex.reCLM.contDiff.contDiffAt.comp x (ht j)).smul (hu _)).add
    ((Complex.imCLM.contDiff.contDiffAt.comp x (ht j)).smul (hu _))

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
