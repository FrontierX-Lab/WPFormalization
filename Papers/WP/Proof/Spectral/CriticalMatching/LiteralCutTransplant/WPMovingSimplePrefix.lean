import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingVagueLowerTail
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingBinSeparation
import Papers.WP.Proof.Spectral.ModelSpectrum.CriticalActualGap

/-! The fixed initial positive spectrum in Theorem 16.1 is eventually
simple with high probability. The condition is checked on the actual
moved counting measure with its original multiplicities. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Filter Set MeasureTheory WP.Probability WP.RandomGeometry
open WP.V5.Spectral.HeckeScalarProof WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.SharpCountMatching
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.CriticalActualGap WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open scoped ENNReal _root_.Topology UpperHalfPlane

private theorem prefix_simple_of_bin_bounds {d : ℕ} (s : Fin (d+1) → ℝ) (δ : ℝ)
    (hs : StrictMono s) (ha : 0 < s 0) (ξ : PointMeasure EdgeDeficit)
    (hξ : ¬ movingEdgeBinMarginBad s δ ξ) (x : EdgeDeficit)
    (hL : s 0 ≤ x.val) (hU : x.val < s (Fin.last d)) : ξ.toMeasure {x} ≤ 1 := by
  let J := Finset.univ.filter (fun i : Fin (d+1) => x.val < s i)
  have hJ : J.Nonempty := ⟨Fin.last d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU⟩⟩
  obtain ⟨k,hk,hMin⟩ := Finset.exists_min_image J Fin.val hJ
  have hk' : x.val < s k := (Finset.mem_filter.mp hk).2
  have h0 : k≠0 := by
    intro he
    rw [he] at hk'
    exact hk'.not_ge hL
  let i := k.pred h0
  have hi : i.succ=k := Fin.succ_pred k h0
  have hK : s i.castSucc ≤ x.val := by
    by_contra! h
    have hh := hMin i.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    rw [←hi,Fin.val_castSucc,Fin.val_succ] at hh
    omega
  have hPos : 0 < s i.castSucc := ha.trans_le (hs.monotone (Fin.zero_le _))
  let B := movingDeficitWindow (s i.castSucc) (s i.succ) hPos
  have hmem : x ∈ B.carrier := ⟨hK,by rwa [hi]⟩
  have hBd : ξ.count EdgeDeficit B ≤ 1 := by
    apply Nat.lt_succ_iff.mp
    by_contra! h
    apply hξ
    left
    refine ⟨i,?_⟩
    rw [show ξ.toMeasure {y | s i.castSucc ≤ y.val ∧ y.val < s i.succ} =
      (ξ.count EdgeDeficit B:ℝ≥0∞) from PointMeasure.count_spec EdgeDeficit ξ B]
    exact_mod_cast h
  exact (measure_mono (singleton_subset_iff.mpr hmem)).trans
    ((PointMeasure.count_spec EdgeDeficit ξ B).trans_le (by exact_mod_cast hBd))

/-- A closed positive-deficit prefix has at least `j` points and every
positive eigenvalue in the prefix has multiplicity one. The spectrum is
the same actual `D_X` used in Theorem 16.1. -/
def MovingSimplePrefix (j : ℕ) (ξ : PointMeasure EdgeDeficit) : Prop :=
  ∃ a : ℝ, 0<a ∧ (j:ℝ≥0∞) ≤ ξ.toMeasure {x | a≤x.val} ∧
    ∀ x : EdgeDeficit, a≤x.val → ξ.toMeasure {x} ≤ 1

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- The simple atoms of the original moved measure are the genuine
one-dimensional eigenspaces of the same closed Laplacian. -/
theorem moving_source_simple_prefix_eq_actual_multiplicity
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (g n : ℕ) (hs : WP.Stable g n) (hPos : 0 < cuspScale g n)
    (X : G.Moduli g n (fun _=>0)) (j : ℕ)
    (h : MovingSimplePrefix j (movingSourceDeficitPoint hG Q g n X)) :
    let Γ := (sourceLift W g n hs X).group
    letI : DiscreteTopology Γ := sourceLift_discrete W g n hs X
    letI : IsCancelSMul Γ ℍ := sourceLift_free W g n hs X
    ∃ a : ℝ, 0 < a ∧
      (j : ℝ≥0∞) ≤ sourcePositiveCount W hG Q g n (1/4-a*(cuspScale g n)^2) X ∧
      ∀ e : ActualOperator.LowEnergy, 0 < e.val → e.val ≤ 1/4-a*(cuspScale g n)^2 →
        IsEigenvalue (ActualOperator.laplacian Γ (hG g n hs X)) e.val →
        multiplicity (ActualOperator.laplacian Γ (hG g n hs X)) e.val = 1 := by
  dsimp only
  let Γ := (sourceLift W g n hs X).group
  let : DiscreteTopology Γ := sourceLift_discrete W g n hs X
  let : IsCancelSMul Γ ℍ := sourceLift_free W g n hs X
  let deficit := movingDeficitOfEnergy (cuspScale g n) hPos
  have hF : Measurable deficit := by
    apply Measurable.subtype_mk
    exact (measurable_const.sub measurable_subtype_coe).div_const _
  have hInj : Function.Injective deficit := by
    intro x y hxy
    apply Subtype.ext
    have he := congrArg Subtype.val hxy
    change (1/4-x.val)/(cuspScale g n)^2 = (1/4-y.val)/(cuspScale g n)^2 at he
    have hh := congrArg (· * (cuspScale g n)^2) he
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hPos).ne',div_mul_cancel₀ _ (sq_pos_of_pos hPos).ne'] at hh
    linarith only [hh]
  obtain ⟨a,ha,hCount,hSimple⟩ := h
  refine ⟨a,ha,?_,?_⟩
  · rwa [movingSourceDeficitPoint_upper_tail hG Q g n hs hPos] at hCount
  · intro e he ht hEig
    have h_a : a≤(deficit e).val := (le_div_iff₀ (sq_pos_of_pos hPos)).mpr (by linarith only [ht])
    have hAtom := hSimple (deficit e) h_a
    rw [movingSourceDeficitPoint,dite_eq_left hPos] at hAtom
    change ((sourceActualPoint W hG Q g n X).toMeasure.map deficit) {deficit e} ≤ 1 at hAtom
    have hSingle : deficit ⁻¹' {deficit e} = {e} := by
      ext f
      exact hInj.eq_iff
    rw [Measure.map_apply hF (measurableSet_singleton _),hSingle,
      sourceActualPoint_of_stable W hG Q g n hs] at hAtom
    change ActualOperator.lowEnergyMeasure Γ (hG g n hs X) {e} ≤ 1 at hAtom
    rw [lowEnergyMeasure_singleton,ite_eq_left he] at hAtom
    exact le_antisymm hAtom (WP.V5.Spectral.FunnelSmallSpectrumProof.one_le_extendedDimension_of_ne_bot _ hEig)

/-- The first `j` actual positive modes exist and are simple with
probability tending to one, in the exact multiplicity-counting measure.
Only the original vague law and first moments are used. -/
theorem wp_actual_moving_simple_prefix_probability
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 0<cuspScale g (n g))
    (h : LawConverges (fun g => wpProbability G g (n g))
      (fun g => movingSourceDeficitPoint hG Q g (n g)) movingEdgePoissonLaw id ∧
      ∀ a : ℝ, 0<a → Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
        (movingSourceDeficitPoint hG Q g (n g) X).toMeasure {x : EdgeDeficit | a≤x.val}
        ∂wpProbability G g (n g)) atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a)))) (j : ℕ) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | ¬ MovingSimplePrefix j (movingSourceDeficitPoint hG Q g (n g) X)}) atTop (𝓝 0) := by
  let μ (g : ℕ) := wpProbability G g (n g)
  let Ξ (g : ℕ) := movingSourceDeficitPoint hG Q g (n g)
  let (g : ℕ) : IsFiniteMeasure (μ g) := wpProbability_isFinite G g (n g)
  have hμ : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun _ => ha.trans_le measureReal_nonneg),fun ε hε => ?_⟩
  let κ := edgeIntensityConstant
  have hκ : 0<κ := by unfold κ edgeIntensityConstant; positivity
  obtain ⟨r,hr,hPo⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((finite_poisson_lower_tail_tendsto_zero j).eventually_lt_const (by linarith : 0<ε/4))).exists
  let a := κ/r
  have ha : 0<a := div_pos hκ hr
  let b := max (a+1) (4*κ/ε + 1)
  have hab : a<b := (lt_add_one a).trans_le (le_max_left _ _)
  have hb := ha.trans hab
  have hbRate : κ/b < ε/4 := by
    have hLT : 4*κ/ε < b := (lt_add_one _).trans_le (le_max_right _ _)
    apply (div_lt_iff₀ hb).mpr
    have hh := (div_lt_iff₀ hε).mp hLT
    nlinarith only [hh]
  let Tail (c : ℝ) (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := (Ξ g X).toMeasure {x | c≤x.val}
  let N (g : ℕ) := {X | Tail a g X < (j:ℝ≥0∞)}
  let U (g : ℕ) := {X | Tail b g X ≠ 0}
  have hN : ∀ᶠ g in atTop, (μ g).real (N g) < ε/4 := by
    have hLaw := wp_actual_moving_edge_lower_tail_probability hG Q n hPos j a ha
      (wp_actual_moving_edge_joint_closed_tail_counts hG Q n h 1 (fun _=>a) (fun _=>ha))
    rw [show edgeIntensityConstant/a=r from div_div_cancel₀ hκ.ne'] at hLaw
    have hLim := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hLaw
    have hNonneg : 0 ≤ Real.exp (-r)*∑ k ∈ Finset.range j,r^k/(k.factorial:ℝ) := by positivity
    rw [ENNReal.toReal_ofReal hNonneg] at hLim
    filter_upwards [hLim.eventually_lt_const hPo,hPos,eventually_ge_atTop (2:ℕ)] with g hg hp hs
    have hSt : WP.Stable g (n g) := by unfold WP.Stable; omega
    let t := 1/4-a*(cuspScale g (n g))^2
    have ht : t<1/4 := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hp))
    have hEq : N g = {X | movingSourcePrefixCount hG Q g (n g) a X < j} := by
      ext X
      change Tail a g X < (j:ℝ≥0∞) ↔ movingSourcePrefixCount hG Q g (n g) a X<j
      rw [movingSourcePrefixCount,dite_eq_left ht,←Nat.cast_lt (α:=ℝ≥0∞),
        sourcePositiveCountNat_cast W hG Q g (n g) t ht X]
      rw [show Tail a g X=sourcePositiveCount W hG Q g (n g) t X from
        movingSourceDeficitPoint_upper_tail hG Q g (n g) hSt hp a X]
    rwa [hEq]
  have hU : ∀ᶠ g in atTop, (μ g).real (U g) < ε/4 := by
    have hB : MeasurableSet {x : EdgeDeficit | b≤x.val} := measurableSet_le measurable_const measurable_subtype_coe
    have hLim := (h.2 b hb).eventually_lt_const
      (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0<ε/4) |>.mpr hbRate)
    filter_upwards [hLim] with g hg
    have hMeas : Measurable (Tail b g) := (pointMeasure_borel_eval_measurable hB).comp
      (movingSourceDeficitPoint_measurable hG Q g (n g))
    have he : U g = {X | 1≤Tail b g X} := by
      ext X
      constructor
      · intro hne
        obtain ⟨x,hx,hAtom⟩ := pointMeasure_exists_atom_of_measure_ne_zero (Ξ g X) hne
        exact (pointMeasure_one_le_singleton _ hAtom).trans (measure_mono (singleton_subset_iff.mpr hx))
      · intro hq hz
        exact (not_le_of_gt (zero_lt_one : (0:ℝ≥0∞)<1)) (hz ▸ hq)
    have hv := mul_meas_ge_le_lintegral (μ := μ g) hMeas 1
    rw [one_mul,←he] at hv
    exact ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr (hv.trans_lt hg)).trans_eq
      (ENNReal.toReal_ofReal (by linarith : 0≤ε/4))
  obtain ⟨d,s,δ,hs,hs₀,hs₁,_,_,_,hBins⟩ := moving_edge_exists_small_mesh_isolated_bins μ Ξ hμ
    (fun g => movingSourceDeficitPoint_measurable hG Q g (n g)) h.1 a b 1 (ε/4) ha hab one_pos (by linarith)
  let F (g : ℕ) := {X | movingEdgeBinMarginBad s δ (Ξ g X)}
  filter_upwards [hN,hU,hBins] with g hn hu hf
  have hSub : {X | ¬ MovingSimplePrefix j (Ξ g X)} ⊆ (N g ∪ U g) ∪ F g := by
    intro X hx
    by_contra hbad
    have hA : X∉N g ∧ X∉U g ∧ X∉F g := by simpa only [mem_union,not_or,and_assoc] using hbad
    apply hx
    refine ⟨a,ha,le_of_not_gt hA.1,?_⟩
    intro x hxA
    by_cases hxB : x.val<b
    · exact prefix_simple_of_bin_bounds s δ hs (hs₀.symm ▸ ha) (Ξ g X) hA.2.2 x (hs₀.symm ▸ hxA) (hs₁.symm ▸ hxB)
    · have h0 : (Ξ g X).toMeasure {x} ≤ Tail b g X := measure_mono (singleton_subset_iff.mpr (not_lt.mp hxB))
      rw [not_not.mp hA.2.1] at h0
      exact h0.trans zero_le_one
  have hB : (μ g).real {X | ¬MovingSimplePrefix j (Ξ g X)} ≤
      (μ g).real (N g) + (μ g).real (U g) + (μ g).real (F g) :=
    (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le (N g) (U g)) le_rfl))
  change (μ g).real (F g)<ε/4 at hf
  change (μ g).real {X | ¬MovingSimplePrefix j (Ξ g X)} < ε
  linarith only [hB,hn,hu,hf,hε]

end WP.V5.Stage1.LiteralCutTransplant
