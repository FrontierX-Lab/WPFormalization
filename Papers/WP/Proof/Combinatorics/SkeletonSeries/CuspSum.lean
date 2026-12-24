import Papers.WP.Proof.Combinatorics.SkeletonSeries.RawSeries
import Papers.WP.Proof.Critical.CutCuspLabels

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.SkeletonSeries
open WP.External WP.Critical

/-- EXACT sum over every ORIGINAL individually labelled cusp assignment for
one fixed actual incidence skeleton and genus vector. Empty fibres, loops,
parallel edges and zero-edge systems are retained. Unstable components are
zero exactly as in the source series, never supplied as WP volume inputs. -/
theorem actual_wp_cusp_label_sum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (a : Fin q → ℕ) (n : ℕ) (x : Fin r → ℝ)
    (hx : ∀ e, 0 ≤ x e) :
    (∑ sigma : Fin n → Fin q,
      if (∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)) then
        (S.cutData a sigma).volumeProduct G x else 0)=
      (n.factorial : ℝ)*PowerSeries.coeff n
        (∏ i, rawBoundarySeries P G (a i) (S.degree i) (physicalLengths S x i)) := by
  rw [←cutCuspLabels_series_coeff n q (fun i => rawBoundarySeries P G (a i) (S.degree i) (physicalLengths S x i))]
  apply Finset.sum_congr rfl
  intro sigma _
  by_cases hs : ∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)
  · rw [ite_eq_left hs]
    unfold MulticurveCutData.volumeProduct
    apply Finset.prod_congr rfl
    intro i _
    rw [factorial_mul_raw_coeff,ite_eq_left ((stable_iff S a sigma i).mp (hs i))]
    exact actual_component_volume S P G a sigma x hx i (hs i)
  · rw [ite_eq_right hs]
    obtain ⟨i,hi⟩ := not_forall.mp hs
    have hterm : ((cutCuspHistogram sigma i).factorial : ℝ)*
        PowerSeries.coeff (cutCuspHistogram sigma i)
          (rawBoundarySeries P G (a i) (S.degree i) (physicalLengths S x i))=0 := by
      rw [factorial_mul_raw_coeff,ite_eq_right (fun h => hi ((stable_iff S a sigma i).mpr h))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) hterm).symm

end WP.V5.Stage1.SkeletonSeries
