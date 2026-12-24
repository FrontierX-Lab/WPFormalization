import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeQ.TrivialPort

/-! Positive exact native root normalizers for all geometric sizes n>=2.
The proof uses the actual one-red root cell and an actual size-(n-1) child,
not a model nondegeneracy assumption or a normalizer asymptotic. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.NativeQ
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor

theorem rootNormalizer_ge_trivial (n : ℕ) (hn : 1 ≤ n) :
    rootDecorationQ {d | d.1 = trivialRootPatch} * ordinaryLeafMass (n-1) ≤ rootNormalizer n := by
  classical
  let S : Set RootDecoration := {d | d.1 = trivialRootPatch}
  have hS : MeasurableSet S := measurableSet_decorationShape trivialRootPatch
  have hb : (fun d : RootDecoration => S.indicator (fun _ => ordinaryLeafMass (n-1)) d) ≤
      fun d => attachOrdinaryChildren d {f | forestLeafCount f = n} := by
    intro d
    change S.indicator (fun _ => ordinaryLeafMass (n-1)) d ≤
      attachOrdinaryChildren d {f | forestLeafCount f = n}
    by_cases hd : d.1 = trivialRootPatch
    · rw [Set.indicator_of_mem (s := S) (a := d) hd]
      rcases d with ⟨p,root⟩
      change p = trivialRootPatch at hd
      subst p
      exact (trivial_attach_size_mass n hn root).symm.le
    · rw [Set.indicator_of_notMem (s := S) (a := d) hd]
      exact bot_le
  rw [rootNormalizer,finiteForestLaw,Measure.bind_apply (measurableSet_forestSize n)
    measurable_attachOrdinaryChildren.aemeasurable]
  calc
    rootDecorationQ {d | d.1 = trivialRootPatch} * ordinaryLeafMass (n-1) =
        ∫⁻ d, S.indicator (fun _ => ordinaryLeafMass (n-1)) d ∂rootDecorationQ := by
      rw [lintegral_indicator_const hS]
      exact mul_comm _ _
    _ ≤ _ := lintegral_mono hb

theorem rootNormalizer_pos (n : ℕ) (hn : 2 ≤ n) (ht : biasedRootPatchMeasure univ ≠ ∞) :
    0 < rootNormalizer n := by
  have hq : 0 < rootDecorationQ {d | d.1 = trivialRootPatch} := by
    exact rootDecorationQ_trivial_red_shape_pos ht (Sum.inl ())
  have hf := ordinaryLeafMass_pos (n-1) (by omega)
  have hp : 0 < rootDecorationQ {d | d.1 = trivialRootPatch} * ordinaryLeafMass (n-1) := by
    apply bot_lt_iff_ne_bot.mpr
    exact mul_ne_zero (ne_of_gt hq) (ne_of_gt hf)
  exact lt_of_lt_of_le hp (rootNormalizer_ge_trivial n (by omega))

end WP.V5.Brownian.BC.NativeQ
