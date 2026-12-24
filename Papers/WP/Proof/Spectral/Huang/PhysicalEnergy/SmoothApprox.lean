import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A compact continuous test on the ORIGINAL open multiplier ray admits
uniform smooth approximation with ONE common compact positive majorant.
This is proved directly from Mathlib, without an approximation result field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.PhysicalEnergy
open MeasureTheory Set Filter TopologicalSpace
open scoped _root_.Topology CompactlySupported Distributions

abbrev SmoothRayTest := TestFunction (⟨Ioi (1 : ℝ),isOpen_Ioi⟩ : Opens ℝ) ℝ ⊤

def rayZeroExtend (f : C_c({x : ℝ // 1<x},ℝ)) (x : ℝ) : ℝ :=
  if hx : 1<x then f ⟨x,hx⟩ else 0

lemma rayZeroExtend_apply (f : C_c({x : ℝ // 1<x},ℝ)) (x : {x : ℝ // 1<x}) :
    rayZeroExtend f x=f x := by simp only [rayZeroExtend,dite_eq_left x.property]

lemma rayZeroExtend_zero_outside (f : C_c({x : ℝ // 1<x},ℝ)) (x : ℝ)
    (hx : x∉Subtype.val '' tsupport f) : rayZeroExtend f x=0 := by
  unfold rayZeroExtend
  split_ifs with hx1
  · apply image_eq_zero_of_notMem_tsupport
    intro hy
    exact hx ⟨⟨x,hx1⟩,hy,rfl⟩
  · rfl

lemma rayZeroExtend_smooth_domain_properties (f : C_c({x : ℝ // 1<x},ℝ)) :
    Continuous (rayZeroExtend f) ∧ HasCompactSupport (rayZeroExtend f) := by
  let K : Set ℝ := Subtype.val '' tsupport f
  have hK : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
  have hK1 : ∀ x∈K,(1 : ℝ)<x := by rintro _ ⟨x,_hx,rfl⟩;exact x.property
  obtain ⟨a,ha1,haK⟩ := hK.exists_forall_le' continuousOn_id hK1
  have hz : ∀ x : ℝ,x<a → rayZeroExtend f x=0 := by
    intro x hx
    apply rayZeroExtend_zero_outside
    intro hxK
    exact not_lt_of_ge (haK x hxK) hx
  have hcOn : ContinuousOn (rayZeroExtend f) (Ioi 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : (fun x : {x : ℝ // 1<x} => rayZeroExtend f x)=(f : {x : ℝ // 1<x} → ℝ) := by
      funext x
      exact rayZeroExtend_apply f x
    change Continuous (fun x : {x : ℝ // 1<x} => rayZeroExtend f x)
    rw [he]
    exact f.continuous
  refine ⟨?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : 1<x
    · exact hcOn.continuousAt (isOpen_Ioi.mem_nhds hx)
    · have hxa : x<a := (not_lt.mp hx).trans_lt ha1
      have he : rayZeroExtend f=ᶠ[𝓝 x](fun _ : ℝ => 0) := by
        filter_upwards [Iio_mem_nhds hxa] with y hy
        exact hz y hy
      exact continuousAt_const.congr_of_eventuallyEq he
  · apply exists_compact_iff_hasCompactSupport.mp
    exact ⟨K,hK,rayZeroExtend_zero_outside f⟩

lemma compact_ray_smooth_unit_cutoff (K : Set ℝ) (hK : IsCompact K) (hK1 : K⊆Ioi 1) :
    ∃ chi : SmoothRayTest,(∀ x : ℝ,0≤chi x ∧ chi x≤1) ∧ ∀ x∈K,chi x=1 := by
  by_cases hne : K.Nonempty
  · obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn hne continuousOn_id
    obtain ⟨b,hb,hmax⟩ := hK.exists_isMaxOn hne continuousOn_id
    have ha1 : (1 : ℝ)<a := hK1 ha
    let q := (1+a)/2
    have hq : 1<q := by dsimp only [q];linarith [ha1]
    have hqa : q<a := by dsimp only [q];linarith [ha1]
    have hab : a≤b := hmin hb
    have hsub : K⊆Ioo q (b+1) := by
      intro x hx
      have hxlo : a≤x := hmin hx
      have hxhi : x≤b := hmax hx
      constructor <;> linarith
    obtain ⟨g,hg,hg01,hgs,hg1⟩ := exists_contDiff_support_eq_eq_one_iff isOpen_Ioo hK.isClosed hsub
    have hts : tsupport g=Icc q (b+1) := by
      rw [tsupport,hgs,closure_Ioo (ne_of_lt (by linarith : q<b+1))]
    refine ⟨⟨g,hg,?_,?_⟩,fun x => hg01 (mem_range_self x),fun x hx => (hg1 x).mp hx⟩
    · rw [HasCompactSupport,hts]
      exact isCompact_Icc
    · rw [hts]
      intro x hx
      exact hq.trans_le hx.1
  · refine ⟨0,fun _ => by simp,?_⟩
    intro x hx
    exact (hne ⟨x,hx⟩).elim

/-- A SINGLE compact smooth chi controls ALL approximations. The weighted
error is stronger than a global sup estimate and is used for true expected
L1 control of the actual spectral sum. -/
theorem continuous_ray_test_smooth_weighted_approximation (f : C_c({x : ℝ // 1<x},ℝ)) :
    ∃ chi : SmoothRayTest,(∀ x : ℝ,0≤chi x ∧ chi x≤1) ∧
      (∀ x : ℝ,chi x*rayZeroExtend f x=rayZeroExtend f x) ∧
      ∀ eps : ℝ,0<eps → ∃ phi : SmoothRayTest,
        ∀ x : ℝ,|phi x-rayZeroExtend f x|≤eps*chi x := by
  let K : Set ℝ := Subtype.val '' tsupport f
  have hK : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
  have hK1 : K⊆Ioi 1 := by rintro _ ⟨x,_hx,rfl⟩;exact x.property
  obtain ⟨chi,hchi,hone⟩ := compact_ray_smooth_unit_cutoff K hK hK1
  have hprod : ∀ x : ℝ,chi x*rayZeroExtend f x=rayZeroExtend f x := by
    intro x
    by_cases hx : x∈K
    · rw [hone x hx,one_mul]
    · rw [rayZeroExtend_zero_outside f x hx,mul_zero]
  refine ⟨chi,hchi,hprod,?_⟩
  intro eps heps
  obtain ⟨hc,hcompact⟩ := rayZeroExtend_smooth_domain_properties f
  obtain ⟨g,hg,hgbound⟩ := (hcompact.uniformContinuous_of_continuous hc).exists_contDiff_dist_le heps
  let phi : SmoothRayTest :=
    ⟨fun x => chi x*g x,chi.contDiff.mul hg,chi.hasCompactSupport.mul_right,
      tsupport_mul_subset_left.trans chi.tsupport_subset⟩
  refine ⟨phi,?_⟩
  intro x
  have he : phi x-rayZeroExtend f x=chi x*(g x-rayZeroExtend f x) := by
    change chi x*g x-rayZeroExtend f x=_
    rw [mul_sub,hprod x]
  rw [he,abs_mul,abs_of_nonneg (hchi x).1,mul_comm eps]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using (hgbound x).le) (hchi x).1

end WP.V5.Spectral.PhysicalEnergy
