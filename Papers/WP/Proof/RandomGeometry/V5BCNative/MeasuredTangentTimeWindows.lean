import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Papers.WP.Proof.Geometry.V5PointedMeasured

/-! The measured upgrade in (Y.14). The actual finite and two-sided coding
windows are translated as in Curien–Le Gall's metric tangent coupling.
The endpoint shared by the left and right windows has zero volume. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

namespace WP.V5.Brownian

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- On an identified pair of coding windows, the finite excursion and the
two-sided coding assign exactly the same volume to every measurable subset
of the matched balls. The preimage conditions require that no times outside
these windows contribute to either ball. -/
theorem measured_tangent_coding_window_pushforward {M P : Type*} [MeasurableSpace M] [MeasurableSpace P]
    (p : ℝ → M) (q : ℝ → P) (f : M → P) (hp : Measurable p) (hq : Measurable q) (hf : Measurable f)
    (A : Set M) (B : Set P) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (T a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hFinSupport : ∀ t ∈ Icc 0 T, p t ∈ A → t ∈ Icc 0 a ∪ Icc b T)
    (hPlaneSupport : ∀ t, q t ∈ B → t ∈ Icc 0 a ∪ Icc (b-T) 0)
    (hFirstMem : ∀ t ∈ Icc 0 a, p t ∈ A ↔ q t ∈ B)
    (hLastMem : ∀ t ∈ Icc b T, p t ∈ A ↔ q (t-T) ∈ B)
    (hFirstMap : ∀ t ∈ Icc 0 a, p t ∈ A → f (p t) = q t)
    (hLastMap : ∀ t ∈ Icc b T, p t ∈ A → f (p t) = q (t-T)) :
    Measure.map f (((volume : Measure ℝ).restrict (Icc 0 T)).map p |>.restrict A) =
      ((volume : Measure ℝ).map q).restrict B := by
  ext C hC
  rw [Measure.map_apply hf hC,Measure.restrict_apply (hf hC),Measure.map_apply hp ((hf hC).inter hA),
    Measure.restrict_apply (hp ((hf hC).inter hA)),Measure.restrict_apply hC,Measure.map_apply hq (hC.inter hB)]
  let D := q ⁻¹' (C ∩ B)
  let S := (p ⁻¹' (f ⁻¹' C ∩ A)) ∩ Icc 0 T
  let I := Ioc 0 a
  let J := Icc b T
  let K := Icc (b-T) 0
  let τ (t : ℝ) := t-T
  have hDM : MeasurableSet D := hq (hC.inter hB)
  have hS : S \ {0} = (D ∩ I) ∪ ((τ ⁻¹' D) ∩ J) := by
    ext t
    constructor
    · rintro ⟨⟨⟨hC',hA'⟩,hT⟩,hn⟩
      have hn' : t ≠ 0 := fun ht => hn ht
      rcases hFinSupport t hT hA' with hm | hm
      · exact Or.inl ⟨⟨(hFirstMap t hm hA') ▸ hC', (hFirstMem t hm).1 hA'⟩,
          ⟨lt_of_le_of_ne hm.1 (Ne.symm hn'),hm.2⟩⟩
      · exact Or.inr ⟨⟨(hLastMap t hm hA') ▸ hC',(hLastMem t hm).1 hA'⟩,hm⟩
    · rintro (⟨⟨hC',hB'⟩,ht⟩ | ⟨⟨hC',hB'⟩,ht⟩)
      · have hta : t ∈ Icc 0 a := ⟨ht.1.le,ht.2⟩
        have hA' := (hFirstMem t hta).2 hB'
        have hC'' : f (p t) ∈ C := by rw [hFirstMap t hta hA']; exact hC'
        exact ⟨⟨⟨hC'',hA'⟩,⟨ht.1.le,ht.2.trans (hab.le.trans hb)⟩⟩,ht.1.ne'⟩
      · have hbt : 0 < t := (ha.trans_lt hab).trans_le ht.1
        have hA' := (hLastMem t ht).2 hB'
        have hC'' : f (p t) ∈ C := by rw [hLastMap t ht hA']; exact hC'
        exact ⟨⟨⟨hC'',hA'⟩,⟨hbt.le,ht.2⟩⟩,hbt.ne'⟩
  have hInf : D = (D ∩ I) ∪ (D ∩ K) := by
    ext t
    constructor
    · intro ht
      rcases hPlaneSupport t ht.2 with h | h
      · by_cases h' : 0 < t
        · exact Or.inl ⟨ht,⟨h',h.2⟩⟩
        · have he : t = 0 := le_antisymm (le_of_not_gt h') h.1
          exact Or.inr ⟨ht,⟨by linarith only [hb,he],he.le⟩⟩
      · exact Or.inr ⟨ht,h⟩
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
  have hDisF : Disjoint (D ∩ I) (τ ⁻¹' D ∩ J) := Set.disjoint_left.mpr fun _ h₁ h₂ =>
    (not_le_of_gt hab) (h₂.2.1.trans h₁.2.2)
  have hDisI : Disjoint (D ∩ I) (D ∩ K) := Set.disjoint_left.mpr fun _ h₁ h₂ =>
    (not_lt_of_ge h₂.2.2) h₁.2.1
  have hMeasτ : Measurable τ := measurable_id.sub_const T
  have hτ : τ ⁻¹' (D ∩ K) = (τ ⁻¹' D) ∩ J := by
    ext t
    change (τ t ∈ D ∧ (b-T ≤ τ t ∧ τ t ≤ 0)) ↔ (τ t ∈ D ∧ (b ≤ t ∧ t ≤ T))
    simp only [τ,sub_le_sub_iff_right,sub_nonpos]
  have hPres : MeasurePreserving τ (volume : Measure ℝ) volume := by
    change MeasurePreserving (fun t : ℝ => t-T) volume volume
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-T)
  have hLate : (volume : Measure ℝ) (τ ⁻¹' D ∩ J) = volume (D ∩ K) := by
    rw [← hτ]
    exact hPres.measure_preimage (hDM.inter measurableSet_Icc).nullMeasurableSet
  change (volume : Measure ℝ) S = volume D
  calc
    _ = volume (S \ {0}) := (measure_sdiff_null (measure_singleton (0:ℝ))).symm
    _ = volume (D ∩ I) + volume (τ ⁻¹' D ∩ J) := by
      rw [hS,measure_union hDisF ((hMeasτ hDM).inter measurableSet_Icc)]
    _ = volume (D ∩ I) + volume (D ∩ K) := by rw [hLate]
    _ = _ := (measure_union hDisI (hDM.inter measurableSet_Icc)).symm.trans (congrArg (volume : Measure ℝ) hInf.symm)

/-- The time interval of duration T has exactly T times the normalized
unit-duration coding measure, as required at T = Λ⁴. -/
theorem coded_duration_measure {X : Type*} [MeasurableSpace X] (p : ℝ → X) (hp : Measurable p)
    (T : ℝ) (hT : 0 < T) :
    ((volume : Measure ℝ).restrict (Icc 0 T)).map (fun t => p (t/T)) =
      ENNReal.ofReal T • ((volume : Measure ℝ).restrict (Icc 0 1)).map p := by
  ext s hs
  have hd : Measurable (fun t : ℝ => t/T) := measurable_id.div_const T
  have hm : Measurable (fun t : ℝ => p (t/T)) := hp.comp hd
  rw [Measure.map_apply hm hs,Measure.restrict_apply (hm hs),
    Measure.smul_apply,Measure.map_apply hp hs,Measure.restrict_apply (hp hs),smul_eq_mul]
  have he : ((fun t : ℝ => p (t/T)) ⁻¹' s) ∩ Icc 0 T =
      (fun t : ℝ => t*T⁻¹) ⁻¹' (p ⁻¹' s ∩ Icc 0 1) := by
    ext t
    simp only [mem_inter_iff,mem_preimage,mem_Icc,← div_eq_mul_inv]
    rw [le_div_iff₀ hT,div_le_iff₀ hT,zero_mul,one_mul]
  rw [he,Real.volume_preimage_mul_right (inv_ne_zero hT.ne'),inv_inv,abs_of_pos hT]

open WP.V5.MeasuredGeometry

/-- When the metric coding coupling identifies the full code preimages of
the original closed balls, its rooted isometry already preserves the entire
natural restricted volume measures on those same balls. -/
theorem measured_tangent_rooted_balls_of_coding_windows
    (X Y : PointedMeasured) (r : ℝ≥0)
    (p : ℝ → X) (q : ℝ → Y) (hp : Measurable p) (hq : Measurable q)
    (T a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hVolX : X.measure = ((volume : Measure ℝ).restrict (Icc 0 T)).map p)
    (hVolY : Y.measure = (volume : Measure ℝ).map q)
    (e : Metric.closedBall X.root (r:ℝ) ≃ᵢ Metric.closedBall Y.root (r:ℝ))
    (hRoot : e ⟨X.root,Metric.mem_closedBall_self r.property⟩ =
      ⟨Y.root,Metric.mem_closedBall_self r.property⟩)
    (hFinSupport : ∀ t ∈ Icc 0 T, p t ∈ Metric.closedBall X.root (r:ℝ) → t ∈ Icc 0 a ∪ Icc b T)
    (hPlaneSupport : ∀ t, q t ∈ Metric.closedBall Y.root (r:ℝ) → t ∈ Icc 0 a ∪ Icc (b-T) 0)
    (hFirstMem : ∀ t ∈ Icc 0 a, p t ∈ Metric.closedBall X.root (r:ℝ) ↔ q t ∈ Metric.closedBall Y.root (r:ℝ))
    (hLastMem : ∀ t ∈ Icc b T, p t ∈ Metric.closedBall X.root (r:ℝ) ↔ q (t-T) ∈ Metric.closedBall Y.root (r:ℝ))
    (hFirstMap : ∀ t ∈ Icc 0 a, ∀ hx : p t ∈ Metric.closedBall X.root (r:ℝ), (e ⟨p t,hx⟩).val = q t)
    (hLastMap : ∀ t ∈ Icc b T, ∀ hx : p t ∈ Metric.closedBall X.root (r:ℝ), (e ⟨p t,hx⟩).val = q (t-T)) :
    RootedMeasuredIsometry (closedBallSpace X r) (closedBallSpace Y r) := by
  classical
  let BX := Metric.closedBall X.root (r:ℝ)
  let BY := Metric.closedBall Y.root (r:ℝ)
  let vx : BX → X := Subtype.val
  let vy : BY → Y := Subtype.val
  have hBX : MeasurableSet BX := Metric.isClosed_closedBall.measurableSet
  have hBY : MeasurableSet BY := Metric.isClosed_closedBall.measurableSet
  let f (x : X) : Y := if hx : x ∈ BX then (e ⟨x,hx⟩).val else Y.root
  have hF (x : X) (hx : x ∈ BX) : f x = (e ⟨x,hx⟩).val := dite_eq_left hx
  have hvx : MeasurableEmbedding vx := MeasurableEmbedding.subtype_coe hBX
  have hvy : MeasurableEmbedding vy := MeasurableEmbedding.subtype_coe hBY
  have hf : Measurable f :=
    (hvy.measurable.comp e.continuous.measurable).dite (g := fun _ : ↥(BXᶜ) => Y.root) measurable_const hBX
  have hP := measured_tangent_coding_window_pushforward p q f hp hq hf BX BY hBX hBY T a b ha hab hb
    hFinSupport hPlaneSupport hFirstMem hLastMem
    (fun t ht hx => (hF (p t) hx).trans (hFirstMap t ht hx))
    (fun t ht hx => (hF (p t) hx).trans (hLastMap t ht hx))
  refine ⟨e,hRoot,?_⟩
  change Measure.map (e : BX → BY) (Measure.comap vx X.measure) = Measure.comap vy Y.measure
  apply hvy.map_injective
  have he : vy ∘ e = f ∘ vx := funext fun x => (hF x.val x.property).symm
  rw [Measure.map_map hvy.measurable e.continuous.measurable,he,← Measure.map_map hf hvx.measurable,
    hvx.map_comap,hvy.map_comap,Subtype.range_coe,Subtype.range_coe,hVolX,hVolY]
  exact hP

end WP.V5.Brownian
