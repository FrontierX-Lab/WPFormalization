import Papers.WP.Proof.Local.MarkedRankModulus
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalArityScale

/-! Uniform physical height comparison for the sampled minimum. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

theorem mean_nonneg : 0 ≤ actualBlackMutantPhysicalLengthMean := by
  apply integral_nonneg
  intro d
  exact Nat.cast_nonneg (α := ℝ) (actualBlackMutantPhysicalEdgeLength d)

theorem rankScale_nonneg : 0 ≤ originalOrdinaryPhysicalArityScale :=
  div_nonneg (div_nonneg mean_nonneg actualOrdinaryRightSiblingMean_pos.le)
    (Real.sqrt_nonneg _)

theorem smul_inf_grid (c : ℝ) (hc : 0 ≤ c) (F : ℕ → ℝ)
    {s : Finset ℕ} (hs : s.Nonempty) :
    s.inf' hs (fun i => c * F i) = c * s.inf' hs F := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hs F
  apply le_antisymm
  · rw [he]
    exact Finset.inf'_le _ hi
  exact Finset.le_inf' hs _ (fun j hj =>
    mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) hc)

theorem sample_lip (w : Word) (x y : I) (f g : C(I, ℝ)) :
    |sampledMin w x y f - sampledMin w x y g| ≤ dist f g := by
  let s := Finset.Icc (min (index w x) (index w y)) (max (index w x) (index w y))
  have hs : s.Nonempty := Finset.nonempty_Icc.mpr min_le_max
  have aux (a b : C(I, ℝ)) : sampledMin w x y a - sampledMin w x y b ≤ dist a b := by
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hs (fun j => b (rankTime w j))
    have hb : sampledMin w x y b = b (rankTime w i) := he
    have ha : sampledMin w x y a ≤ a (rankTime w i) := Finset.inf'_le _ hi
    rw [hb]
    exact (sub_le_sub ha (le_refl _)).trans ((le_abs_self _).trans
      ((Real.dist_eq _ _).symm.le.trans (ContinuousMap.dist_apply_le_dist _)))
  exact abs_sub_le_iff.mpr ⟨aux f g,(aux g f).trans_eq (dist_comm _ _)⟩

def leafFactor (N : ℕ) := Real.sqrt N / Real.sqrt ((N : ℝ) + 1)

theorem leafFactor_bounds (N : ℕ) : leafFactor N ∈ Icc (0 : ℝ) 1 := by
  unfold leafFactor
  refine ⟨by positivity,(div_le_one (by positivity)).mpr (Real.sqrt_le_sqrt ?_)⟩
  linarith

def wordScale (N : ℕ) (w : Word) :=
  (actualBlackMutantPhysicalLengthMean / actualOrdinaryRightSiblingMean) *
    Real.sqrt ((w.length : ℝ) / ((N : ℝ) + 1))

theorem wordScale_nonneg (N : ℕ) (w : Word) : 0 ≤ wordScale N w :=
  mul_nonneg (div_nonneg mean_nonneg actualOrdinaryRightSiblingMean_pos.le)
    (Real.sqrt_nonneg _)

theorem sampledMin_smul (w : Word) (x y : I) (f : C(I, ℝ)) {a : ℝ} (ha : 0 ≤ a) :
    sampledMin w x y (a • f) = a * sampledMin w x y f :=
  smul_inf_grid a ha (fun i => f (rankTime w i)) _

theorem min_conversion {N : ℕ} (hn : 0 < N) (t : FiniteTree) (x y : I) :
    let w := ordinaryMarkedWordReadout t
    sampledMin w x y (wordScale N w • originalOrdinaryTreeArityPath t) =
      actualBlackMutantPhysicalLengthMean * leafFactor N *
        scaledMinimum N t (index w x) (index w y) := by
  intro w
  have h := actualOrdinaryRightSiblingMean_pos
  have hr : 0 < Real.sqrt N := by positivity
  rw [sampledMin_smul w x y _ (wordScale_nonneg _ _)]
  unfold scaledMinimum gridMinimum grid
  dsimp only
  rw [smul_inf_grid _ (Real.sqrt_nonneg _)]
  unfold wordScale sampledMin leafFactor
  rw [Real.sqrt_div (by positivity)]
  field_simp
  rfl

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
