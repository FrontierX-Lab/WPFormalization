import Papers.WP.Proof.External.MirzakhaniIntegration
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-! At a FIXED genuine cut type, the original actual boundary WP volumes
are exactly the existing finite-degree polynomial. Compact-box control uses
that identity alone, without a large-genus or all-marking asymptotic bound. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set MeasureTheory
open scoped BigOperators
namespace WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP WP.External

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)

def actualBoundaryVolumePolynomial (g n : ℕ) (L : Fin n → ℝ) : ℝ :=
  ∑ d ∈ degreeTuples g n, geometricBracket (G.classes g n) d *
    ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ (d i) * (2 * d i + 1).factorial)

theorem actualBoundaryVolumePolynomial_continuous (g n : ℕ) :
    Continuous (actualBoundaryVolumePolynomial G g n) := by
  unfold actualBoundaryVolumePolynomial
  fun_prop

theorem wpVolume_eq_actualBoundaryVolumePolynomial (g n : ℕ) (hs : Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    wpVolume G g n L = actualBoundaryVolumePolynomial G g n L :=
  G.volume_polynomial g n L hs hL

def actualCutVolumePolynomial {n r : ℕ} (D : MulticurveCutData n r) (x : Fin r → ℝ) : ℝ :=
  ∏ c : Fin D.components,
    actualBoundaryVolumePolynomial G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c)

theorem cut_boundaryLengths_continuous {n r : ℕ} (D : MulticurveCutData n r)
    (c : Fin D.components) : Continuous (fun x : Fin r → ℝ => D.boundaryLengths x c) := by
  apply continuous_pi
  intro i
  unfold MulticurveCutData.boundaryLengths
  split <;> fun_prop

theorem actualCutVolumePolynomial_continuous {n r : ℕ} (D : MulticurveCutData n r) :
    Continuous (actualCutVolumePolynomial G D) := by
  apply continuous_finsetProd
  intro c _
  exact (actualBoundaryVolumePolynomial_continuous G (D.genus c) (D.boundaryCount c)).comp
    (cut_boundaryLengths_continuous D c)

theorem volumeProduct_eq_actualCutVolumePolynomial {n r : ℕ} (D : MulticurveCutData n r)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e) :
    D.volumeProduct G x = actualCutVolumePolynomial G D x := by
  apply Finset.prod_congr rfl
  intro c _
  apply wpVolume_eq_actualBoundaryVolumePolynomial G _ _ (hs c)
  intro i
  unfold MulticurveCutData.boundaryLengths
  split <;> first | exact le_rfl | exact hx _

theorem fixed_cut_volume_compact_bound {n r : ℕ} (D : MulticurveCutData n r)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c)) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin r → ℝ,
      (∀ e, x e ∈ Icc (0 : ℝ) R) → D.volumeProduct G x ≤ C := by
  have hcomp : IsCompact (Icc (fun _ : Fin r => (0 : ℝ)) (fun _ => R)) := isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.bddAbove_image
    (actualCutVolumePolynomial_continuous G D).continuousOn
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro x hx
  rw [volumeProduct_eq_actualCutVolumePolynomial G D hs x (fun e => (hx e).1)]
  have hmem : x ∈ Icc (fun _ : Fin r => (0 : ℝ)) (fun _ => R) :=
    ⟨fun e => (hx e).1, fun e => (hx e).2⟩
  exact (hC (mem_image_of_mem _ hmem)).trans
    ((le_abs_self C).trans (le_add_of_nonneg_right (by norm_num)))

end WP.V5.Stage1.RegularizedHeat.HeatExpectation
