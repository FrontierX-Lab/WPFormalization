import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.GenericMesh
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.CoefficientDefinitions

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.SaddleExtension
open Set Filter WP.Coefficients WP.Task2.CoefficientsWindows
open scoped Topology

lemma linearMesh_eq_naturalMesh (P : PsiTheory) (g : ℕ) (α : ℝ) :
    linearMeshProfile P g α=naturalMesh (logComparisonG P g) ((g:ℝ)*α)/g := by
  dsimp only [linearMeshProfile,naturalMesh]
  ring

lemma actual_discreteSlope_antitone (P : PsiTheory) (g : ℕ) (hg : 1≤g) :
    AntitoneOn (discreteSlope (logComparisonG P g)) (Iio (3*g-2)) := by
  have he (k : ℕ) (hk : k<3*g-2) : discreteSlope (logComparisonG P g) k= -adjacentLogRatio P g k := by
    dsimp only [discreteSlope]
    linarith only [logComparisonG_increment P g k hg hk]
  intro i hi j hj hij
  rw [he i hi,he j hj]
  exact neg_le_neg (adjacentLogRatio_monotone P g hg hi hj hij)

theorem linear_mesh_values_and_concavity_proof (P : PsiTheory) (g : ℕ) (hg : 1≤g) :
    (∀ k : ℕ,k≤3*g-2 → linearMeshProfile P g ((k:ℝ)/g)=logComparisonG P g k/g) ∧
    ConcaveOn ℝ (Icc (0:ℝ) (((3*g-2:ℕ):ℝ)/(g:ℝ))) (linearMeshProfile P g) := by
  have hgp : 0<(g:ℝ) := by exact_mod_cast (show 0<g by omega)
  constructor
  · intro k _
    rw [linearMesh_eq_naturalMesh,mul_div_cancel₀ _ hgp.ne',naturalMesh_nat]
  · refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have hxg : (g:ℝ)*x∈Icc (0:ℝ) ((3*g-2:ℕ):ℝ) := by
      constructor
      · exact mul_nonneg hgp.le hx.1
      · calc _≤(g:ℝ)*(((3*g-2:ℕ):ℝ)/g) := mul_le_mul_of_nonneg_left hx.2 hgp.le
             _=_ := mul_div_cancel₀ _ hgp.ne'
    have hyg : (g:ℝ)*y∈Icc (0:ℝ) ((3*g-2:ℕ):ℝ) := by
      constructor
      · exact mul_nonneg hgp.le hy.1
      · calc _≤(g:ℝ)*(((3*g-2:ℕ):ℝ)/g) := mul_le_mul_of_nonneg_left hy.2 hgp.le
             _=_ := mul_div_cancel₀ _ hgp.ne'
    have hh := (naturalMesh_concave (logComparisonG P g) (3*g-2) (by omega)
      (actual_discreteSlope_antitone P g hg)).2 hxg hyg ha hb hab
    simp only [smul_eq_mul] at hh ⊢
    rw [linearMesh_eq_naturalMesh,linearMesh_eq_naturalMesh,linearMesh_eq_naturalMesh]
    have he : (g:ℝ)*(a*x+b*y)=a*((g:ℝ)*x)+b*((g:ℝ)*y) := by ring
    rw [he]
    convert div_le_div_of_nonneg_right hh hgp.le using 1
    ring

end WP.V5.CoefficientsVolume.SaddleExtension
