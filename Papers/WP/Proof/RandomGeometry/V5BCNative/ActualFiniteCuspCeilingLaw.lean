import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualWPCuspRankMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCuspRankUniform
import Mathlib.Probability.IdentDistrib

/-! The ordinary two ceiling marks and the distinguished-cusp ceiling
mark give identical distance laws on the same physical finite WP tree. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval
namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.External WP.External.HyperbolicPacking

private theorem finite_lintegral_full_rank (N : ℕ) (f : Fin (N+2) → ℝ≥0∞) :
    (∫⁻ u : I, f (originalFullCuspRank N u)) = (((N+2:ℕ):ℝ≥0∞)⁻¹) * ∑ j, f j := by
  rw [←lintegral_map (measurable_of_countable f) (measurable_originalFullCuspRank N),
    originalFullCuspRank_map_uniform,lintegral_smul_measure,lintegral_count,tsum_fintype,
    smul_eq_mul]

private theorem finite_lintegral_full_rank_pair (N : ℕ)
    (f : Fin (N+2) → Fin (N+2) → ℝ≥0∞) :
    (∫⁻ u : I×I, f (originalFullCuspRank N u.1) (originalFullCuspRank N u.2)) =
      (((N+2:ℕ):ℝ≥0∞)⁻¹)*(((N+2:ℕ):ℝ≥0∞)⁻¹) * ∑ i, ∑ j, f i j := by
  have hm : Measurable (fun u : I×I => f (originalFullCuspRank N u.1) (originalFullCuspRank N u.2)) :=
    (measurable_of_countable (fun u : Fin (N+2)×Fin (N+2) => f u.1 u.2)).comp
      (((measurable_originalFullCuspRank N).comp measurable_fst).prodMk
        ((measurable_originalFullCuspRank N).comp measurable_snd))
  rw [Measure.volume_eq_prod,lintegral_prod _ hm.aemeasurable]
  simp_rw [finite_lintegral_full_rank N (f _)]
  have hsum : Measurable (fun x : I => ∑ j, f (originalFullCuspRank N x) j) :=
    (measurable_of_countable (fun i : Fin (N+2) => ∑ j, f i j)).comp (measurable_originalFullCuspRank N)
  rw [lintegral_const_mul _ hsum,finite_lintegral_full_rank N (fun i => ∑ j, f i j),mul_assoc]

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N+2)} {F : ClassicalFiniteGeometrySource}

/-- The unscaled literal finite proxies have equal laws on the actual
normalized WP tree and two independent uniform times. In the second
variable the distinguished original cusp is fixed. -/
theorem actual_finite_cusp_ceilingPair_identDistrib_origin
    (U : ClassicalWPSource B) (hRelabel : WP.V5.CuspOpening.ClassicalWPPhysicalCuspRelabeling U)
    (D : ClassicalFiniteWPDictionary B N hs (U.typeData 0 (N+2) hs) F) (hN : 2 ≤ N) :
    let Q := (strictFiniteBCTreeLaw N).prod (volume : Measure (I×I))
    IdentDistrib (fun z : StrictFiniteTree 0×(I×I) => actualFiniteCuspRankMatrix F N z.1
      (originalFullCuspRank N z.2.1) (originalFullCuspRank N z.2.2))
      (fun z : StrictFiniteTree 0×(I×I) => actualFiniteCuspRankMatrix F N z.1
        (Fin.last (N+1)) (originalFullCuspRank N z.2.1)) Q Q := by
  intro Q
  let f (z : StrictFiniteTree 0×(I×I)) := actualFiniteCuspRankMatrix F N z.1
    (originalFullCuspRank N z.2.1) (originalFullCuspRank N z.2.2)
  let g (z : StrictFiniteTree 0×(I×I)) := actualFiniteCuspRankMatrix F N z.1
    (Fin.last (N+1)) (originalFullCuspRank N z.2.1)
  have hU : Measurable (fun z : StrictFiniteTree 0×(I×I) => originalFullCuspRank N z.2.1) :=
    (measurable_originalFullCuspRank N).comp measurable_snd.fst
  have hV : Measurable (fun z : StrictFiniteTree 0×(I×I) => originalFullCuspRank N z.2.2) :=
    (measurable_originalFullCuspRank N).comp measurable_snd.snd
  let matrix (z : StrictFiniteTree 0×(Fin (N+2)×Fin (N+2))) :=
    actualFiniteCuspRankMatrix F N z.1 z.2.1 z.2.2
  let pair (z : StrictFiniteTree 0×(I×I)) :=
    (z.1,(originalFullCuspRank N z.2.1,originalFullCuspRank N z.2.2))
  let row (z : StrictFiniteTree 0×(I×I)) :=
    (z.1,(Fin.last (N+1),originalFullCuspRank N z.2.1))
  have hM : Measurable matrix := measurable_actualFiniteCuspRankMatrix F N
  have hPair : Measurable pair := measurable_fst.prodMk (hU.prodMk hV)
  have hRow : Measurable row := measurable_fst.prodMk (measurable_const.prodMk hU)
  have hf : Measurable f := by
    change Measurable (matrix ∘ pair)
    exact hM.comp hPair
  have hg : Measurable g := by
    change Measurable (matrix ∘ row)
    exact hM.comp hRow
  refine ⟨hf.aemeasurable,hg.aemeasurable,?_⟩
  apply Measure.ext
  intro s hs
  let φ : ℝ → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hφ : Measurable φ := measurable_const.indicator hs
  have hSingle (t : StrictFiniteTree 0) :
      (∫⁻ z : I×I, φ (g (t,z))) =
        (((N+2:ℕ):ℝ≥0∞)⁻¹) * ∑ j, φ (actualFiniteCuspRankMatrix F N t (Fin.last (N+1)) j) := by
    let k (i : Fin (N+2)) := φ (actualFiniteCuspRankMatrix F N t (Fin.last (N+1)) i)
    have hk : Measurable (fun z : I×I => k (originalFullCuspRank N z.1)) :=
      (measurable_of_countable k).comp ((measurable_originalFullCuspRank N).comp measurable_fst)
    change (∫⁻ z : I×I, k (originalFullCuspRank N z.1)) = _
    rw [Measure.volume_eq_prod,lintegral_prod _ hk.aemeasurable]
    simp only [lintegral_const,measure_univ,mul_one]
    exact finite_lintegral_full_rank N k
  have hBoth (t : StrictFiniteTree 0) :
      (∫⁻ z : I×I, φ (f (t,z))) =
        (((N+2:ℕ):ℝ≥0∞)⁻¹)*(((N+2:ℕ):ℝ≥0∞)⁻¹) * ∑ i, ∑ j,
          φ (actualFiniteCuspRankMatrix F N t i j) :=
    finite_lintegral_full_rank_pair N (fun i j => φ (actualFiniteCuspRankMatrix F N t i j))
  have hD : (∫⁻ z, φ (f z) ∂Q) = ∫⁻ z, φ (g z) ∂Q := by
    have hF' : Measurable (fun z => φ (f z)) := hφ.comp hf
    have hG' : Measurable (fun z => φ (g z)) := hφ.comp hg
    change (∫⁻ z, φ (f z) ∂(strictFiniteBCTreeLaw N).prod (volume : Measure (I×I))) =
      ∫⁻ z, φ (g z) ∂(strictFiniteBCTreeLaw N).prod (volume : Measure (I×I))
    rw [lintegral_prod _ hF'.aemeasurable,lintegral_prod _ hG'.aemeasurable]
    simp_rw [hBoth,hSingle]
    have hEntry (i j : Fin (N+2)) : Measurable (fun t : StrictFiniteTree 0 =>
        φ (actualFiniteCuspRankMatrix F N t i j)) := by
      let read (t : StrictFiniteTree 0) := (t,(i,j))
      have hr : Measurable read := measurable_id.prodMk measurable_const
      change Measurable (φ ∘ (matrix ∘ read))
      exact hφ.comp (hM.comp hr)
    have hA : Measurable (fun t : StrictFiniteTree 0 => ∑ i, ∑ j,
        φ (actualFiniteCuspRankMatrix F N t i j)) :=
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hEntry i j
    have hB : Measurable (fun t : StrictFiniteTree 0 => ∑ j,
        φ (actualFiniteCuspRankMatrix F N t (Fin.last (N+1)) j)) :=
      Finset.measurable_sum _ fun j _ => hEntry _ j
    rw [lintegral_const_mul _ hA,lintegral_const_mul _ hB]
    exact actual_finite_full_cusp_pair_eq_origin_row_lintegral U hRelabel D hN φ hφ
  rw [←lintegral_indicator_one (μ := Q.map f) hs,←lintegral_indicator_one (μ := Q.map g) hs]
  change (∫⁻ y, φ y ∂Q.map f) = ∫⁻ y, φ y ∂Q.map g
  rw [lintegral_map hφ hf,lintegral_map hφ hg]
  exact hD

end WP.V5.Brownian.BC
