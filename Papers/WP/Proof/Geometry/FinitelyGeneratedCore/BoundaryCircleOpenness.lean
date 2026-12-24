import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding
import Mathlib.Topology.Order.IntermediateValue

/-! An embedded circle is open in a space locally covered by open intervals. -/

noncomputable section

open Set Metric Topology unitInterval

namespace WP.V5.Stage1.FGCore

open WP.External.ShortLoopStraighteningGeometry WP.Topology.PlanarJordanBridge
open WP.Topology.SimpleLoopPrimitive

private theorem circleParam_injOn_short_interval (t r : ℝ) (hr : r ≤ 1 / 4) :
    InjOn circleParam (Icc (t-r) (t+r)) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro a ha b hb he
  have hEq := AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero he
  have hSub : Icc (t-r) (t+r) ⊆ Ico (t-r) (t-r+1) :=
    fun _ hx => ⟨hx.1,by linarith [hx.2]⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := t-r)
    (hSub ha) (hSub hb)).mp hEq

private theorem embedded_interval_open_image_of_subset
    {X : Type} [TopologicalSpace X] [T2Space X]
    (a : C(I, X)) (hInj : Function.Injective a)
    (hOpen : IsOpen (a '' Ioo (0 : I) 1))
    (J : Set I) (hJ : IsOpen J) (hSub : J ⊆ Ioo (0 : I) 1) :
    IsOpen (a '' J) := by
  have hE := (a.continuous.isClosedEmbedding hInj).toIsEmbedding
  obtain ⟨W,hW,hEq⟩ := hE.isInducing.isOpen_iff.mp hJ
  have hIm : a '' J = (a '' Ioo (0 : I) 1) ∩ W := by
    apply Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      refine ⟨⟨s,hSub hs,rfl⟩,?_⟩
      change s ∈ a ⁻¹' W
      rwa [hEq]
    · rintro _ ⟨⟨s,hs,rfl⟩,hsW⟩
      exact ⟨s,hEq ▸ (show s ∈ a ⁻¹' W from hsW),rfl⟩
  rw [hIm]
  exact hOpen.inter hW

private theorem local_circle_range_neighborhood
    {X : Type} [TopologicalSpace X] [T2Space X]
    (f : ClosedLoop X) (hf : f.Simple) (t : I)
    (a : C(I, X)) (ha : Function.Injective a)
    (hOp : IsOpen (a '' Ioo (0 : I) 1))
    (ht : f.map t ∈ a '' Ioo (0 : I) 1) :
    ∃ U : Set X, IsOpen U ∧ f.map t ∈ U ∧ U ⊆ f.trace := by
  classical
  let g : ℝ → X := sphereMap f ∘ circleParam
  have hgc : Continuous g := (sphereMap f).continuous.comp continuous_circleParam
  have hg (s : I) : g s.val = f.map s := sphereMap_circleParam f s
  have hRange : range g ⊆ f.trace := by
    rintro _ ⟨s,rfl⟩
    obtain ⟨u,hu,he⟩ := circleParam_surjOn (mem_univ (circleParam s))
    let v : I := ⟨u,hu⟩
    have h := congrArg (sphereMap f) he
    change g u = g s at h
    exact ⟨v,(hg v).symm.trans h⟩
  obtain ⟨R,hR,hSub⟩ := Metric.mem_nhds_iff.mp
    ((hOp.preimage hgc).mem_nhds (show g t.val ∈ a '' Ioo (0 : I) 1 from (hg t).symm ▸ ht))
  let r := min (R/2) (1 / 4)
  have hr : 0 < r := lt_min (half_pos hR) (by norm_num)
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  let L := t.val - r
  let H := t.val + r
  have htLH : L < t.val ∧ t.val < H := by dsimp [L,H]; constructor <;> linarith
  have hLH : L < H := htLH.1.trans htLH.2
  have hGood (s : ℝ) (hs : s ∈ Icc L H) : g s ∈ a '' Ioo (0 : I) 1 := by
    apply hSub
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [L,H] at hs
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let E := (a.continuous.isClosedEmbedding ha).toIsEmbedding.toHomeomorph
  let c (s : ℝ) : ℝ := if hs : s ∈ Icc L H then
    (E.symm ⟨g s,(image_subset_range _ _) (hGood s hs)⟩).val else 0
  have hA (s : ℝ) (hs : s ∈ Icc L H) :
      ∃ v ∈ Ioo (0 : I) 1, v.val = c s ∧ a v = g s := by
    obtain ⟨v,hv,hEq⟩ := hGood s hs
    refine ⟨v,hv,?_ ,hEq⟩
    rw [show c s = (E.symm ⟨g s,(image_subset_range _ _) (hGood s hs)⟩).val
      from dite_eq_left hs]
    apply congrArg Subtype.val
    apply E.injective
    rw [E.apply_symm_apply]
    exact Subtype.ext hEq
  have hcc : ContinuousOn c (Icc L H) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hh : Continuous (fun s : Icc L H =>
        E.symm ⟨g s.val,(image_subset_range _ _) (hGood s.val s.property)⟩) :=
      E.symm.continuous.comp ((hgc.comp continuous_subtype_val).subtype_mk _)
    convert continuous_subtype_val.comp hh using 1
    ext s
    exact dite_eq_left s.property
  have hcI : InjOn c (Icc L H) := by
    intro s hs u hu hEq
    obtain ⟨v,_,hV,hVS⟩ := hA s hs
    obtain ⟨w,_,hW,hWU⟩ := hA u hu
    have hvw : v = w := Subtype.ext (hV.trans (hEq.trans hW.symm))
    have hgu : g s = g u := hVS.symm.trans (hvw ▸ hWU)
    exact circleParam_injOn_short_interval t.val r (min_le_right _ _) hs hu
      (sphereMap_injective f hf hgu)
  have htC : t.val ∈ Icc L H := ⟨htLH.1.le,htLH.2.le⟩
  have h0 : L ∈ Icc L H := left_mem_Icc.mpr hLH.le
  have h1 : H ∈ Icc L H := right_mem_Icc.mpr hLH.le
  obtain ⟨v,hv,hvC,hvE⟩ := hA t.val htC
  have hB (s : ℝ) (hs : s ∈ Icc L H) : 0 < c s ∧ c s < 1 := by
    obtain ⟨w,hw,he,_⟩ := hA s hs
    exact he ▸ hw
  let J := (Subtype.val : I → ℝ) ⁻¹' Ioo (min (c L) (c H)) (max (c L) (c H))
  have hJ : IsOpen J := isOpen_Ioo.preimage continuous_subtype_val
  have hJS : J ⊆ Ioo (0 : I) 1 := by
    intro s hs
    change min (c L) (c H) < s.val ∧ s.val < max (c L) (c H) at hs
    exact ⟨(lt_min (hB L h0).1 (hB H h1).1).trans hs.1,
      hs.2.trans (max_lt (hB L h0).2 (hB H h1).2)⟩
  have hVI : c '' Ioo L H = Ioo (min (c L) (c H)) (max (c L) (c H)) := by
    rcases hcc.strictMonoOn_of_injOn_Icc' hLH.le hcI with hh | hh
    · have hEnds := hh h0 h1 hLH
      rw [min_eq_left hEnds.le,max_eq_right hEnds.le]
      exact hcc.image_Ioo_of_strictMonoOn hLH.le hh
    · have hEnds := hh h0 h1 hLH
      rw [min_eq_right hEnds.le,max_eq_left hEnds.le]
      exact hcc.image_Ioo_of_strictAntiOn hLH.le hh
  have hvJ : v ∈ J := by
    change v.val ∈ Ioo (min (c L) (c H)) (max (c L) (c H))
    rw [hvC,←hVI]
    exact ⟨t.val,htLH,rfl⟩
  refine ⟨a '' J,embedded_interval_open_image_of_subset a ha hOp J hJ hJS,?_ ,?_⟩
  · exact ⟨v,hvJ,hvE.trans (hg t)⟩
  · rintro _ ⟨w,hw,rfl⟩
    change w.val ∈ Ioo (min (c L) (c H)) (max (c L) (c H)) at hw
    rw [←hVI] at hw
    obtain ⟨s,hs,hC⟩ := hw
    obtain ⟨u,_,huC,huE⟩ := hA s (Ioo_subset_Icc_self hs)
    have he : u = w := Subtype.ext (huC.trans hC)
    exact (he ▸ huE).symm ▸ hRange (mem_range_self s)

/-- The original trace of a continuous simple closed loop is open when points
admit genuine embedded interval neighborhoods. The proof is one-dimensional
and uses strict monotonicity and the intermediate value theorem in those charts. -/
theorem simple_loop_trace_isOpen_of_interval_neighborhoods
    {X : Type} [TopologicalSpace X] [T2Space X]
    (f : ClosedLoop X) (hf : f.Simple)
    (hCharts : ∀ x : X, ∃ a : C(I, X), Function.Injective a ∧
      IsOpen (a '' Ioo (0 : I) 1) ∧ x ∈ a '' Ioo (0 : I) 1) :
    IsOpen f.trace := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨t,rfl⟩
  obtain ⟨a,ha,hOpen,ht⟩ := hCharts (f.map t)
  obtain ⟨U,hU,htU,hSub⟩ := local_circle_range_neighborhood f hf t a ha hOpen ht
  exact Filter.mem_of_superset (hU.mem_nhds htU) hSub

end WP.V5.Stage1.FGCore
