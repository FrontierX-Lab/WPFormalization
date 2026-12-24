import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.UniformCount
import Mathlib.Topology.Sequences

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators Topology
universe u v
namespace WP.V5.Stage1.SmallWaist
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar
open WP.V5.Stage1.CompactCapRoot WP.V5.Stage1.ActualBoundaryGraph

/-- A genuine bound for the exact limiting one-edge profile on the entire
closed physical box, including zero. -/
lemma limiting_planar_density_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (hlam : 0<lam) (L0 : ℝ) :
    ∃M : ℝ,0<M ∧ ∀L∈Icc (0 : ℝ) L0,|positivePlanarDensity P G lam L|≤M := by
  let x : ℝ := XR (densityY lam)
  have hx : x∈Ioo (0 : ℝ) xCritical := by
    have hs := (Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
    simpa only [show 2*(lam/2)=lam by ring] using hs
  have hY : densityY lam∈Icc (0 : ℝ) y₀ :=
    ⟨(Analysis.densityY_spec _ hlam.le).1.1,(Analysis.densityY_spec _ hlam.le).1.2.le⟩
  obtain ⟨M,hM,hcap⟩ := single_cap_value_bound P G L0
  obtain ⟨D,hD,hboundary⟩ := boundaryFactor_uniform_compact_bound L0
  let A : ℝ := lam/((2*Real.pi^2)*x)
  refine ⟨(|A|+1)*D*M,by positivity,?_⟩
  intro L hL
  have hc := hcap L hL x ⟨hx.1.le,hx.2.le⟩
  have he := CapFunctional.actual_single_cap_is_planar P G L hL.1 x ⟨hx.1.le,hx.2⟩
  have hcb : |(planarCapSeries P G L x).re|≤M := by
    rw [←he,←singleton_cap_value P G L x,abs_of_nonneg hc.1]
    exact hc.2
  have hbb : |boundaryFactor (densityY lam) L|≤D := by
    rw [abs_of_pos (boundaryFactor_pos _ _)]
    exact hboundary _ hY _ hL
  change |A*boundaryFactor (densityY lam) L*(planarCapSeries P G L x).re|≤_
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul (by linarith : |A|≤|A|+1) hbb (abs_nonneg _) (by positivity))
    hcb (abs_nonneg _) (by positivity)

/-- The removed limiting integral has the SAME compact-density
uniform physical profile control. No limiting-integral bound is assumed. -/
lemma limiting_planar_density_compact_upper (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (a b : ℝ) (ha : 0<a) (L0 : ℝ) :
    ∃C : ℝ,0<C ∧ ∀lam∈Icc a b,∀L∈Icc (0 : ℝ) L0,
      |positivePlanarDensity P G lam L|≤C := by
  let x : ℝ→ℝ := fun lam => XR (densityY lam)
  let A : ℝ→ℝ := fun lam => lam/((2*Real.pi^2)*x lam)
  have hx (lam : ℝ) (h : lam∈Icc a b) : x lam∈Ioo (0 : ℝ) xCritical := by
    have hs := (Analysis.physicalDensitySaddle_spec (lam/2) (by have := ha.trans_le h.1;positivity)).1
    simpa only [show 2*(lam/2)=lam by ring] using hs
  have hY : ContinuousOn densityY (Icc a b) :=
    Analysis.chain_densityY_continuousOn.mono (fun _ h => ha.le.trans h.1)
  have hxc : ContinuousOn x (Icc a b) := WP.XR_continuous.comp_continuousOn hY
  have hAc : ContinuousOn A (Icc a b) := continuousOn_id.div
    (continuousOn_const.mul hxc) (fun lam h => mul_ne_zero (by positivity) (hx lam h).1.ne')
  obtain ⟨K,hKb⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
  obtain ⟨M,hM,hcap⟩ := single_cap_value_bound P G L0
  obtain ⟨D,hD,hboundary⟩ := boundaryFactor_uniform_compact_bound L0
  refine ⟨(|K|+1)*D*M,by positivity,?_⟩
  intro lam hlam L hL
  have hA : |A lam|≤|K|+1 := by
    have hh := hKb lam hlam
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (by linarith [le_abs_self K])
  have hc := hcap L hL (x lam) ⟨(hx lam hlam).1.le,(hx lam hlam).2.le⟩
  have he := CapFunctional.actual_single_cap_is_planar P G L hL.1 (x lam)
    ⟨(hx lam hlam).1.le,(hx lam hlam).2⟩
  have hcb : |(planarCapSeries P G L (x lam)).re|≤M := by
    rw [←he,←singleton_cap_value P G L (x lam),abs_of_nonneg hc.1]
    exact hc.2
  have hYmem : densityY lam∈Icc (0 : ℝ) y₀ :=
    ⟨(Analysis.densityY_spec _ (ha.le.trans hlam.1)).1.1,
     (Analysis.densityY_spec _ (ha.le.trans hlam.1)).1.2.le⟩
  have hbb : |boundaryFactor (densityY lam) L|≤D := by
    rw [abs_of_pos (boundaryFactor_pos _ _)]
    exact hboundary _ hYmem _ hL
  change |A lam*boundaryFactor (densityY lam) L*(planarCapSeries P G L (x lam)).re|≤_
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul hA hbb (abs_nonneg _) (by positivity)) hcb
    (abs_nonneg _) (by positivity)

/-- The actual ALL-allocation coefficient envelope is uniform for n/g
in any fixed compact subinterval of (0,infinity). This derives uniformity
from the already proved moving-density theorem, rather than assuming a
supremum/count-density bound or restricting the physical waist away from0. -/
theorem planar_density_compact_upper (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (a b : ℝ) (ha : 0<a) (L0 : ℝ) (hL0 : 0≤L0) :
    ∃C : ℝ,0<C ∧ ∃N : ℕ,∀g : ℕ,N≤g → ∀n : ℕ,
      (n : ℝ)/(g : ℝ)∈Icc a b → ∀L∈Icc (0 : ℝ) L0,
      |planarCutDensity P g n L/(g : ℝ)|≤C := by
  by_contra! h
  have hbad (j : ℕ) : ∃g : ℕ,j≤g ∧ ∃n : ℕ,
      (n : ℝ)/(g : ℝ)∈Icc a b ∧ ∃L : ℝ,L∈Icc (0 : ℝ) L0 ∧
      (j : ℝ)+1 < |planarCutDensity P g n L/(g : ℝ)| := by
    obtain ⟨g,hg,n,hn,L,hL,hh⟩ := h ((j : ℝ)+1) (by positivity) j
    exact ⟨g,hg,n,hn,L,hL,hh⟩
  choose gs hgs ns hns Ls hLs hbadval using hbad
  have hg : Tendsto gs atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hj.trans (hgs j)
  obtain ⟨lam,hlam,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hns
  have hlamp : 0<lam := ha.trans_le hlam.1
  have hφtop := hφ.tendsto_atTop
  have hmove := planar_density_moving_limit P G (gs ∘ φ) (ns ∘ φ) (hg.comp hφtop)
    lam hlamp hlim L0 hL0 (Ls ∘ φ) (fun j => hLs (φ j))
  obtain ⟨M,hM,hMb⟩ := limiting_planar_density_bound P G lam hlamp L0
  have hbounded : ∀ᶠj in atTop,
      |planarCutDensity P (gs (φ j)) (ns (φ j)) (Ls (φ j))/(gs (φ j) : ℝ)|≤M+1 := by
    filter_upwards [Metric.tendsto_nhds.mp hmove 1 (by norm_num)] with j hj
    have hdiff : |planarCutDensity P (gs (φ j)) (ns (φ j)) (Ls (φ j))/(gs (φ j) : ℝ)-
        positivePlanarDensity P G lam (Ls (φ j))|<1 := by
      simpa only [Real.dist_eq,sub_zero,Function.comp_apply] using hj
    have htri := abs_add_le
      (planarCutDensity P (gs (φ j)) (ns (φ j)) (Ls (φ j))/(gs (φ j) : ℝ)-
        positivePlanarDensity P G lam (Ls (φ j)))
      (positivePlanarDensity P G lam (Ls (φ j)))
    simp only [sub_add_cancel] at htri
    have hm := hMb (Ls (φ j)) (hLs (φ j))
    linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (M+1)
  obtain ⟨j,hj,hjK⟩ := (hbounded.and (hφtop.eventually_ge_atTop K)).exists
  have hb := hbadval (φ j)
  have hk : (K : ℝ)≤(φ j : ℝ) := by exact_mod_cast hjK
  linarith

end WP.V5.Stage1.SmallWaist
