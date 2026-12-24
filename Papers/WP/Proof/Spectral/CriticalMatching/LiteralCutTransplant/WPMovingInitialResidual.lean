import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingPrefixLaw
import Papers.WP.Proof.Spectral.CriticalMatching.ActualCuspidalExclusion.ExpectedWindow
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingVagueLowerTail

/-! The fixed initial list in Corollary 16.2 is isolated by a physical
threshold with at least that many modes and no cuspidal mode. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.RandomGeometry
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.ActualCuspidalExclusion WP.V5.Stage1.SharpCountMatching
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open scoped ENNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B : SourceBundle A hc₀} {W : ClassicalWPSource B}
  (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)

/-- With probability tending to one, an actual closed subquarter spectral
window contains the first `j` positive modes with multiplicity and has only
residual modes. The total lower-tail law is the count conclusion of 16.1. -/
theorem wp_moving_initial_list_residual
    (n : ℕ→ℕ) (j : ℕ)
    (hN : ∀ a>0,Tendsto (fun g=>wpProbability G g (n g)
      {X | movingSourcePrefixCount hG Q g (n g) a X<j}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(edgeIntensityConstant/a))*
        ∑ k ∈ Finset.range j,(edgeIntensityConstant/a)^k/(k.factorial:ℝ)))))
    (hCusp : ∀ a>0,Tendsto (fun g=>wpProbability G g (n g)
      {X | sourceCuspWindow W hG g (n g) (1/4-a*(cuspScale g (n g))^2) X≠0}) atTop (𝓝 0)) :
    Tendsto (fun g=>wpProbability G g (n g) {X | ¬∃ a>0,
      j ≤ movingSourcePrefixCount hG Q g (n g) a X ∧
      sourceCuspWindow W hG g (n g) (1/4-a*(cuspScale g (n g))^2) X=0}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_cases hεtop : ε=⊤
  · exact Eventually.of_forall fun _=>hεtop ▸ le_top
  let δ := ε.toReal/2
  have hδ : 0<δ := div_pos (ENNReal.toReal_pos hε.ne' hεtop) (by norm_num)
  have hδ' : 0<ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  let κ := edgeIntensityConstant
  have hκ : 0<κ := by unfold κ edgeIntensityConstant; positivity
  obtain ⟨r,hr,hCDF⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((finite_poisson_lower_tail_tendsto_zero j).eventually_lt_const hδ)).exists
  let a := κ/r
  have ha : 0<a := div_pos hκ hr
  have he : edgeIntensityConstant/a=r := by
    change κ/(κ/r)=r
    field_simp [hκ.ne',hr.ne']
  have hL := hN a ha
  rw [he] at hL
  have hLT : ENNReal.ofReal (Real.exp (-r)*∑ k ∈ Finset.range j,r^k/(k.factorial:ℝ))<ENNReal.ofReal δ :=
    ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr hCDF
  filter_upwards [hL.eventually_le_const hLT,(hCusp a ha).eventually_le_const hδ'] with g hL hU
  let μ := wpProbability G g (n g)
  let A := {X | movingSourcePrefixCount hG Q g (n g) a X<j}
  let B := {X | sourceCuspWindow W hG g (n g) (1/4-a*(cuspScale g (n g))^2) X≠0}
  have hSub : {X | ¬∃ b>0,j ≤ movingSourcePrefixCount hG Q g (n g) b X ∧
      sourceCuspWindow W hG g (n g) (1/4-b*(cuspScale g (n g))^2) X=0} ⊆ A∪B := by
    intro X hX
    by_contra hx
    have hh : X∉A ∧ X∉B := not_or.mp hx
    exact hX ⟨a,ha,Nat.le_of_not_gt hh.1,not_not.mp hh.2⟩
  refine ((measure_mono hSub).trans (measure_union_le A B)).trans ?_
  have hSum : μ A+μ B≤ENNReal.ofReal δ+ENNReal.ofReal δ := add_le_add hL hU
  apply hSum.trans_eq
  rw [←ENNReal.ofReal_add hδ.le hδ.le,show δ+δ=ε.toReal by dsimp only [δ]; ring,ENNReal.ofReal_toReal hεtop]

end WP.V5.Stage1.LiteralCutTransplant
