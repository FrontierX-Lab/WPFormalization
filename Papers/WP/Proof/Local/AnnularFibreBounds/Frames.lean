import Papers.WP.Proof.Local.AnnularFibreBounds.Fundamental
import Papers.WP.Proof.Local.PositiveTupleExpansion.Cutoff
import Papers.WP.Proof.Local.TupleAnnular.CyclicConfiguration

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
namespace WP.V5.Stage1.AnnularBound
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.FixedTuple
open WP.V5.Local.TupleAnnular WP.V5.Local.FrameHaar
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.CyclicUnfold

lemma cyclic_tuple_sum_off_generator (Gamma : SurfaceGroup) (c : PSL2)
    (hGamma : Gamma.val.group=Subgroup.zpowers c) (R : ℝ) (j : ℕ) (hj : 0<j)
    (f : (Fin j→PSL2)→ℝ≥0∞) (x : PSL2)
    (hx : ¬dist (x • UpperHalfPlane.I) (c • (x • UpperHalfPlane.I))≤R) :
    tupleSum Gamma R j univ f x=0 := by
  have hw : ∀ a : PrimitiveDeckTuple Gamma j,x∉windowFrames Gamma R j a := by
    intro a ha
    let i : Fin j:=⟨0,hj⟩
    have hc : c∈Gamma.val.group:=hGamma ▸ Subgroup.mem_zpowers c
    have hm : (a.val i:PSL2)∈Subgroup.zpowers c:=hGamma ▸ (a.property.2 i).1
    have he:=WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse Gamma.val.group hc (a.property.2 i) hm
    have hh:=ha i
    change displacement (x⁻¹*(a.val i:PSL2)*x)≤R at hh
    rw [read_displacement] at hh
    rcases he with he|he
    · exact hx (he ▸ hh)
    · rw [he,inverse_displacement_at] at hh
      exact hx hh
  unfold tupleSum
  apply ENNReal.tsum_eq_zero.mpr
  intro a
  simp only [Set.mem_univ,ite_true,Set.indicator_of_notMem (hw a)]

lemma modelFrameHaar_root_set (s : Set ℍ) (hs : MeasurableSet s) :
    modelFrameHaar ((fun x : PSL2=>x • UpperHalfPlane.I) ⁻¹' s)=volume s := by
  let _:=rotationAngleLaw_isProbability
  have hm : MeasurableSet ((fun x : PSL2=>x • UpperHalfPlane.I) ⁻¹' s):=
    hs.preimage (continuous_id.smul continuous_const).measurable
  rw [modelFrameHaar,Measure.map_apply continuous_modelFrame.measurable hm]
  have he : modelFrame ⁻¹' ((fun x : PSL2=>x • UpperHalfPlane.I) ⁻¹' s)=s ×ˢ univ := by
    ext p
    simp only [mem_preimage,modelFrame_smul_I,mem_prod,mem_univ,and_true]
  rw [he,Measure.prod_prod]
  simp

open WP.V5.Local.Factorial.InversionProof

lemma positive_ordered_tuple_card_le_two {a : Type*} [DecidableEq a]
    (s : Finset a) (hs : s.card≤2) (j : ℕ) (hj : 0<j) :
    Fintype.card (OrderedTuple s j)≤2 := by
  rw [orderedTuple_card]
  apply (Nat.descFactorial_le j hs).trans
  by_cases hj2 : j≤2
  · have he : j=1∨j=2:=by omega
    rcases he with rfl|rfl <;>norm_num
  · rw [Nat.descFactorial_of_lt (by omega : 2<j)]
    omega

lemma cyclic_tuple_sum_le_two (Gamma : SurfaceGroup) (c : PSL2)
    (hGamma : Gamma.val.group=Subgroup.zpowers c) (R : ℝ) (j : ℕ) (hj : 0<j)
    (f : (Fin j→PSL2)→ℝ≥0∞) (B : ℝ≥0∞) (hB : ∀ a,f a≤B) (x : PSL2) :
    tupleSum Gamma R j univ f x≤2*B := by
  rw [tupleSum_eq_finite]
  have hc : (framedConfiguration Gamma R x).atoms.card≤2:=
    primitiveConfiguration_cyclic_cap (reframedSurface Gamma x) R (x⁻¹*c*x)
      (reframe_cyclic Gamma c hGamma x)
  have hn:=positive_ordered_tuple_card_le_two _ hc j hj
  calc
    _ ≤ ∑ _t : OrderedTuple (framedConfiguration Gamma R x).atoms j,B := by
      apply Finset.sum_le_sum
      intro t _ht
      simpa only [Set.mem_univ,ite_true] using hB (fun i=>(t.val i).val)
    _ = (Fintype.card (OrderedTuple (framedConfiguration Gamma R x).atoms j):ℝ≥0∞)*B := by simp
    _ ≤ _:=mul_le_mul_left (by exact_mod_cast hn) B

/-- Actual cyclic fibre absolute-count bound by the TRUE root area in any
proved frame fundamental strip. No root-area estimate is assumed. -/
theorem cyclic_frame_NN_bound_by_area (Gamma : SurfaceGroup) (c : PSL2)
    (hGamma : Gamma.val.group=Subgroup.zpowers c) (D : Set ℍ) (hD : MeasurableSet D)
    (hFD : IsFundamentalDomain (Deck Gamma) ((fun x : PSL2=>x • UpperHalfPlane.I) ⁻¹' D) modelFrameHaar)
    (R : ℝ) (j : ℕ) (hj : 0<j) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (B : ℝ≥0∞) (hB : ∀ a,f a≤B) :
    (∫⁻ fr,quotientTupleSum Gamma R j univ (univ_tuple_invariant _ j) f fr ∂frameMeasure Gamma)≤
      (2:ℝ≥0∞)*B*volume {z : ℍ | z∈D ∧ dist z (c • z)≤R} := by
  let FH:=fixedFrameHaarGeometry
  let _ : Measure.IsHaarMeasure modelFrameHaar:=FH.haar
  let _ : SMulInvariantMeasure (Deck Gamma) PSL2 modelFrameHaar:=
    ⟨fun a _ hs=>SMulInvariantMeasure.measure_preimage_smul (a:PSL2) hs⟩
  let S : Set PSL2:={x | dist (x • UpperHalfPlane.I) (c • (x • UpperHalfPlane.I))≤R}
  have hk : Continuous (fun x : PSL2=>x • UpperHalfPlane.I):=
    (continuous_smul : Continuous (fun p : PSL2×ℍ=>p.1 • p.2)).comp
      (continuous_id.prodMk continuous_const)
  have hcAct : Continuous (fun z : ℍ=>c • z):=
    (continuous_smul : Continuous (fun p : PSL2×ℍ=>p.1 • p.2)).comp
      (continuous_const.prodMk continuous_id)
  have hS : MeasurableSet S:=(isClosed_le (hk.dist (hcAct.comp hk)) continuous_const).measurableSet
  have hPhys : MeasurableSet {z : ℍ | z∈D ∧ dist z (c • z)≤R}:=
    hD.inter (isClosed_le (continuous_id.dist hcAct) continuous_const).measurableSet
  have hb (x : PSL2) : tupleSum Gamma R j univ f x≤S.indicator (fun _=>(2:ℝ≥0∞)*B) x := by
    by_cases hx : x∈S
    · rw [Set.indicator_of_mem hx]
      exact cyclic_tuple_sum_le_two Gamma c hGamma R j hj f B hB x
    · rw [Set.indicator_of_notMem hx,cyclic_tuple_sum_off_generator Gamma c hGamma R j hj f x hx]
  calc
    _ = ∫⁻ x in frameFundamentalSet Gamma,tupleSum Gamma R j univ f x ∂modelFrameHaar := by
      rw [frameMeasure_eq_restricted_modelHaar]
      exact lintegral_map (measurable_quotientTupleSum Gamma R j univ (univ_tuple_invariant _ j) f hf)
        (continuous_frameProjection Gamma).measurable
    _ = ∫⁻ x in (fun x : PSL2=>x • UpperHalfPlane.I) ⁻¹' D,tupleSum Gamma R j univ f x ∂modelFrameHaar :=
      (FH.fundamental Gamma).setLIntegral_eq hFD _
        (fun g x=>tupleSum_deck_mul Gamma R j univ (univ_tuple_invariant _ j) f g x)
    _ ≤ ∫⁻ x in (fun x : PSL2=>x • UpperHalfPlane.I) ⁻¹' D,
        S.indicator (fun _=>(2:ℝ≥0∞)*B) x ∂modelFrameHaar := lintegral_mono hb
    _ = _ := by
      rw [lintegral_indicator hS,lintegral_const,Measure.restrict_apply_univ,
        Measure.restrict_apply hS]
      have he : S∩((fun x : PSL2=>x • UpperHalfPlane.I) ⁻¹' D)=
          (fun x : PSL2=>x • UpperHalfPlane.I) ⁻¹' {z : ℍ | z∈D ∧ dist z (c • z)≤R} := by
        ext x
        exact and_comm
      rw [he,modelFrameHaar_root_set _ hPhys]

end WP.V5.Stage1.AnnularBound
