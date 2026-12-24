import Papers.WP.Proof.Local.UniversalCyclicModels.ModelFibres

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
namespace WP.V5.Stage1.CyclicModels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.FixedTuple
open WP.V5.Local.CarrierIntegrability WP.V5.Stage1.CyclicUnfold
open WP.Geometry.HyperbolicModel.Axial

lemma read_displacement (c h : PSL2) :
    displacement (h⁻¹*c*h)=dist (h • UpperHalfPlane.I) (c • (h • UpperHalfPlane.I)) := by
  have hh:=(isometry_smul ℍ h).dist_eq UpperHalfPlane.I ((h⁻¹*c*h) • UpperHalfPlane.I)
  change dist UpperHalfPlane.I ((h⁻¹*c*h) • UpperHalfPlane.I)=_
  simpa only [mul_smul,smul_inv_smul] using hh.symm

lemma inverse_displacement_at (c : PSL2) (z : ℍ) : dist z (c⁻¹ • z)=dist z (c • z) := by
  have hh:=(isometry_smul ℍ c).dist_eq z (c⁻¹ • z)
  simpa only [smul_inv_smul,dist_comm] using hh.symm

/-- No positive primitive tuple fits a window smaller than the positive
translation lower bound of its complete cyclic cover. -/
theorem cyclic_frame_cutoff (Gamma : SurfaceGroup) (c : PSL2)
    (hGamma : Gamma.val.group=Subgroup.zpowers c) (L : ℝ)
    (hlower : ∀ z : ℍ,L≤dist z (c • z)) (R : ℝ) (hR : R<L) (j : ℕ) (hj : 0<j)
    (f : (Fin j→PSL2)→ℝ≥0∞) (fr : FrameBundle Gamma) :
    quotientTupleSum Gamma R j univ (univ_tuple_invariant _ j) f fr=0 := by
  induction fr using Quotient.inductionOn with
  | h x =>
    change tupleSum Gamma R j univ f x=0
    have hw : ∀ a : PrimitiveDeckTuple Gamma j,x∉windowFrames Gamma R j a := by
      intro a ha
      let i : Fin j:=⟨0,hj⟩
      have hc : c∈Gamma.val.group:=hGamma ▸ Subgroup.mem_zpowers c
      have hm : (a.val i:PSL2)∈Subgroup.zpowers c:=hGamma ▸ (a.property.2 i).1
      have he:=WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse Gamma.val.group hc (a.property.2 i) hm
      have hp : L≤displacement (readTuple Gamma j x a i) := by
        change L≤displacement (x⁻¹*(a.val i:PSL2)*x)
        rw [read_displacement]
        rcases he with he|he
        · rw [he];exact hlower _
        · rw [he,inverse_displacement_at];exact hlower _
      exact (not_le_of_gt hR) (hp.trans (ha i))
    unfold tupleSum
    apply ENNReal.tsum_eq_zero.mpr
    intro a
    simp only [Set.mem_univ,ite_true,Set.indicator_of_notMem (hw a)]

theorem hyperbolic_fibres_cutoff (L : ℝ) (hL : 0<L) (R : ℝ) (hR : R<L)
    (j : ℕ) (hj : 0<j) (f : (Fin j→PSL2)→ℝ) :
    hyperbolicSignedFibre L hL R j f=0 := by
  have hlower : ∀ z : ℍ,L≤dist z (projectSL (diagonal L) • z) := by
    intro z
    change L≤dist z (diagonal L • z)
    simpa only [abs_of_pos hL] using abs_le_diagonal_displacement L z
  unfold hyperbolicSignedFibre signedQuotientTupleSum
  simp_rw [cyclic_frame_cutoff (hyperbolicModel L hL) _ (hyperbolicModel_group L hL) L hlower R hR j hj]
  simp

theorem hyperbolic_NN_fibres_cutoff (L : ℝ) (hL : 0<L) (R : ℝ) (hR : R<L)
    (j : ℕ) (hj : 0<j) (f : (Fin j→PSL2)→ℝ≥0∞) :
    hyperbolicNNFibre L hL R j f=0 := by
  have hlower : ∀ z : ℍ,L≤dist z (projectSL (diagonal L) • z) := by
    intro z
    change L≤dist z (diagonal L • z)
    simpa only [abs_of_pos hL] using abs_le_diagonal_displacement L z
  unfold hyperbolicNNFibre
  simp_rw [cyclic_frame_cutoff (hyperbolicModel L hL) _ (hyperbolicModel_group L hL) L hlower R hR j hj]
  exact lintegral_zero

end WP.V5.Stage1.CyclicModels
