import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeResidueSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeBranchResolution

/-! The two branch equations give compatible presentations of Ω and the actual residue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 2400

open TensorProduct KaehlerDifferential WP.AlgebraicGeometry.MarkedCurves
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.GRR

variable {R A C B : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [Algebra.Etale A B] [Module.FaithfullyFlat A B]
  (L : ActualRelativeAffineCanonicalLine R A) (c : ActualAffineRelativeNodeChartMaps R C B)

def branchForms : B × B →ₗ[B] Ω[B⁄R] where
  toFun z := z.1 • KaehlerDifferential.D R B (x c) - z.2 • KaehlerDifferential.D R B (y c)
  map_add' u v := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' t v := by simp [smul_sub,mul_smul]

theorem branch_forms_frame (z : B × B) :
    actualAffineNodeDifferentialFrame c (branchForms c z) = branchMid c z := by
  obtain ⟨hx,hy⟩ := logDiff_axes c
  unfold logDiff at hx hy
  simp only [branchForms,LinearMap.coe_mk,AddHom.coe_mk,map_sub,map_smul,hx,hy,smul_eq_mul,
    mul_neg,sub_neg_eq_add,branchMid]

theorem cotangent_resolution (ha : c.smoothing ∈ nonZeroDivisors C) :
    Function.Injective (branchTop c) ∧ Function.Exact (branchTop c) (branchForms c) ∧
      Function.Surjective (branchForms c) := by
  refine ⟨top_injective c,?_,?_⟩
  · intro z
    rw [← top_exact c ha,← branch_forms_frame]
    exact (map_eq_zero_iff _ (chart_injective c ha)).symm
  intro ω
  obtain ⟨z,hz⟩ := (mid_exact c _).mp
    ((fundamental_exact c _).mpr ⟨ω,rfl⟩)
  exact ⟨z,chart_injective c ha ((branch_forms_frame c z).trans hz)⟩

def branchCanonical : B × B →ₗ[B] B ⊗[A] L.coefficientModule :=
  (L.extensionFundamental (T := B)).comp (branchForms c)

theorem branch_canonical_frame (z : B × B) :
    nativeFrame L c (branchCanonical L c z) = branchMid c z :=
  (nativeFrame_fundamental L c _).trans (branch_forms_frame c z)

theorem canonical_resolution (ha : c.smoothing ∈ nonZeroDivisors C) :
    Function.Injective (branchTop c) ∧ Function.Exact (branchTop c) (branchCanonical L c) ∧
    Function.Exact (branchCanonical L c) (residue L c) ∧ Function.Surjective (residue L c) := by
  refine ⟨top_injective c,?_,?_,residue_surjective L c⟩
  · intro z
    rw [← top_exact c ha,← branch_canonical_frame L]
    exact (map_eq_zero_iff _ (nativeFrame L c).injective).symm
  intro u
  rw [native_exact L c]
  constructor
  · rintro ⟨ω,rfl⟩
    obtain ⟨z,rfl⟩ := (cotangent_resolution c ha).2.2 ω
    exact ⟨z,rfl⟩
  rintro ⟨z,rfl⟩
  exact ⟨branchForms c z,rfl⟩

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
