import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkPhase
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionCoordinates
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Covering.Quotient

/-! Product coordinates keep the collision section as the first coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open WP.CircleLift WP.Topology.PlanarJordanBridge
open Surface.Sphere.Monodromy

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a : E} {g : E → ℂ}

open ComplexEtale.Forget.Fibre.Division

theorem section_coordinates (hg : AnalyticAt ℂ g a) (h₀ : g a = 0) (hn : fderiv ℂ g a ≠ 0)
    {W : Set E} (hW : W ∈ 𝓝 a) :
    ∃ (T : E → E) (R : ℂ × E → E) (r : ℝ), 0 < r ∧
      (∀ᶠ z in 𝓝 a, ContinuousAt T z ∧ g z ∈ ball 0 r ∧ T z ∈ ball a r ∧ R (g z,T z) = z) ∧
      ∀ p ∈ ball (0 : ℂ) r ×ˢ ball a r, ContinuousAt R p ∧ R p ∈ W ∧ g (R p) = p.1 := by
  let L := fderiv ℂ g a
  obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  let v := (L w)⁻¹ • w
  have hv : L v = 1 := by rw [show v = (L w)⁻¹ • w from rfl,
    map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  let T (z : E) := z + (g z - L (z - a)) • v
  have he : T a = a := by simp [T, h₀]
  have hL : AnalyticAt ℂ (fun z => L (z - a)) a :=
    (L.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have ha : AnalyticAt ℂ T a :=
    analyticAt_id.add ((hg.sub hL).smul analyticAt_const)
  have hId : HasStrictFDerivAt id (ContinuousLinearMap.id ℂ E) a := hasStrictFDerivAt_id a
  have hd : HasStrictFDerivAt (fun z => L (z - a)) L a :=
    L.hasStrictFDerivAt.comp a (hId.sub_const a)
  have hD : HasStrictFDerivAt T (ContinuousLinearMap.id ℂ E) a := by
    have hh : HasStrictFDerivAt g L a := hg.hasStrictFDerivAt
    convert hId.add ((hh.sub hd).smul_const v) using 1
    · rfl
    ext x
    simp
  obtain ⟨U, hu, hu', hl, hr⟩ := inverse ha he hD
  have key (z : E) : L (T z - a) = g z := by
    simp only [T, map_sub, map_add, map_smul, hv, smul_eq_mul]
    ring
  let S (p : ℂ × E) := p.2 + (p.1 - L (p.2 - a)) • v
  have hs : Continuous S := continuous_snd.add ((continuous_fst.sub
    (L.continuous.comp (continuous_snd.sub continuous_const))).smul continuous_const)
  have hsa : S (0,a) = a := by simp [S]
  have ht : Tendsto S (𝓝 (0,a)) (𝓝 a) := by
    simpa only [hsa] using hs.tendsto (0,a)
  have hR : ∀ᶠ p in 𝓝 (0,a), ContinuousAt (U ∘ S) p ∧ U (S p) ∈ W ∧ g (U (S p)) = p.1 := by
    have hw : Tendsto U (𝓝 a) (𝓝 a) := by simpa only [hu'] using hu.continuousAt.tendsto
    filter_upwards [ht.eventually hr,ht.eventually hu.eventually_analyticAt,
      (hw.comp ht).eventually hW] with p hp hp' hp''
    refine ⟨hp'.continuousAt.comp hs.continuousAt,hp'',?_⟩
    rw [← key (U _),hp]
    simp only [S,add_sub_right_comm,map_add,map_smul,hv,smul_eq_mul,mul_one]
    abel
  obtain ⟨r,hr',hsub⟩ := Metric.mem_nhds_iff.mp hR
  refine ⟨T,U ∘ S,r,hr',?_,fun _ hp => hsub ?_⟩
  swap
  · rw [mem_ball,Prod.dist_eq]
    exact max_lt (mem_ball.mp hp.1) (mem_ball.mp hp.2)
  have h₁ := hg.continuousAt.tendsto
  have h₂ := ha.continuousAt.tendsto
  rw [h₀] at h₁
  rw [he] at h₂
  filter_upwards [ha.eventually_analyticAt,h₁.eventually (ball_mem_nhds _ hr'),
    h₂.eventually (ball_mem_nhds _ hr'),hl] with z hz h₁' h₂' hz'
  exact ⟨hz.continuousAt,h₁',h₂',by simp only [Function.comp_apply,S,key,sub_self,
    zero_smul,add_zero,hz']⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
