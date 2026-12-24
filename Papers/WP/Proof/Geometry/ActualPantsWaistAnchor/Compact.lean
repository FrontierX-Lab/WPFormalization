import Papers.WP.Proof.Geometry.ActualPantsWaistAnchor.Axis
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots
import Mathlib.Algebra.Order.ToIntervalMod

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsWaistAnchor
open Set Metric WP.V5.Task2.CriticalMoving WP.V5.Stage1.PantsGeneratingPair
open WP.V5.Spectral.FunnelPingPongProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

/-- Continuity of the ACTUAL explicit waist frame on a positive compact
physical window; no selected-normal-form continuity is assumed. -/
lemma continuous_waistFrame (d S:ℝ) (hd:0<d) :
    Continuous (fun s:Icc d S=>waistFrame s.val (hd.trans_le s.property.1)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · change Continuous (fun s:Icc d S=>Real.exp (s.val/4)/(Real.exp (s.val/4)-Real.exp (-s.val/4)))
    fun_prop (disch:=intro x;exact (sub_pos.mpr (source_endpoints_order x.val (hd.trans_le x.property.1))).ne')
  · change Continuous (fun s:Icc d S=>Real.exp (-s.val/4))
    fun_prop
  · change Continuous (fun s:Icc d S=>1/(Real.exp (s.val/4)-Real.exp (-s.val/4)))
    fun_prop (disch:=intro x;exact (sub_pos.mpr (source_endpoints_order x.val (hd.trans_le x.property.1))).ne')
  · exact continuous_const

/-- A SINGLE genuine upper bound on the moving full fundamental axis
segment, before all physical waist parameters and all phases. -/
theorem compact_waist_axis_budget (d S:ℝ) (hd:0<d) :
    ∃C:ℝ,0<C ∧ ∀s∈Icc d S,∀hs:0<s,∀t∈Icc (0:ℝ) S,
      dist UpperHalfPlane.I (waistAxis s hs t)≤C := by
  let f:(Icc d S)×Icc (0:ℝ) S→ℍ:=fun p=>waistAxis p.1.val (hd.trans_le p.1.property.1) p.2.val
  have hf : Continuous f :=
    ((continuous_waistFrame d S hd).comp continuous_fst).smul
      (isometry_axis.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have hdist : Continuous (fun p=>dist UpperHalfPlane.I (f p)):=continuous_const.dist hf
  obtain ⟨M,hM⟩:=(isCompact_univ: IsCompact (univ:Set ((Icc d S)×Icc (0:ℝ) S))).bddAbove_image hdist.continuousOn
  refine ⟨max 1 M,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro s hs hspos t ht
  have hh : dist UpperHalfPlane.I (f (⟨s,hs⟩,⟨t,ht⟩))≤M:=hM ⟨(⟨s,hs⟩,⟨t,ht⟩),mem_univ _,rfl⟩
  exact hh.trans (le_max_right _ _)

/-- EVERY actual point of the complete waist axis admits a genuine
integer power of the original AB deck element in this same bounded
fundamental segment. No bounded-connector premise is supplied. -/
theorem compact_waist_deck_normalization (d S:ℝ) (hd:0<d) :
    ∃C:ℝ,0<C ∧ ∀s∈Icc d S,∀hs:0<s,∀p∈range (waistAxis s hs),
      ∃m:ℤ,dist UpperHalfPlane.I ((generatingWord (2*Real.cosh (s/4)) 1)^m • p)≤C := by
  obtain ⟨C,hC,hbound⟩:=compact_waist_axis_budget d S hd
  refine ⟨C,hC,?_⟩
  rintro s hs hspos _ ⟨t,rfl⟩
  let m:ℤ:= -(toIcoDiv hspos 0 t)
  have hm : t+(m:ℝ)*s=toIcoMod hspos 0 t := by
    have hh:=self_sub_toIcoDiv_zsmul hspos 0 t
    rw [zsmul_eq_mul] at hh
    dsimp only [m]
    rw [Int.cast_neg,neg_mul,←sub_eq_add_neg]
    exact hh
  have hmod:=toIcoMod_mem_Ico' hspos t
  refine ⟨m,?_⟩
  rw [PrimitiveRoots.zpow_smul_axis _ _ _ (actual_AB_axis_translates s hspos),hm]
  exact hbound s hs hspos _ ⟨hmod.1,hmod.2.le.trans hs.2⟩

end WP.V5.Stage1.PantsWaistAnchor
