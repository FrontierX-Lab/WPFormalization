import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedLocalIntegral

/-! A finite subdivision proves the exchange formula on compact supports. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

open MeasureTheory
variable (R : P.Pairs) (u v : Cutoff P) {F G : RealModel d → ℝ}
    {S T : Set (RealModel d)}

private theorem finite_transfer (hs : Function.support F ⊆ v.realSupport)
    (h : ∀ z ∈ u.realSupport, ∃ U ∈ 𝓝 z, ∀ W ⊆ U, W ⊆ u.realSupport →
      MeasurableSet W → Transferred R u v F G W) :
    Transferred R u v F G u.realSupport := by
  classical
  choose U hU ha using fun z : u.realSupport => h z z.property
  obtain ⟨t, ht⟩ := u.compactReal.elim_finite_subcover (fun z => interior (U z))
    (fun _ => isOpen_interior) fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hU ⟨x,hx⟩)⟩
  suffices h' : ∀ W ⊆ ⋃ z ∈ t, interior (U z), W ⊆ u.realSupport → MeasurableSet W →
      Transferred R u v F G W from h' _ ht Set.Subset.rfl u.compactReal.measurableSet
  clear ht
  induction t using Finset.induction_on with
  | empty =>
    intro W hw _ _
    have he : W = ∅ := Set.eq_empty_of_subset_empty (by simpa using hw)
    rw [he]
    exact transfer_empty R u v
  | @insert z t _ ih =>
    intro W hw hsW hm
    let A := interior (U z)
    have ho : MeasurableSet A := isOpen_interior.measurableSet
    have hl := ha z (W ∩ A) (Set.inter_subset_right.trans interior_subset)
      (Set.inter_subset_left.trans hsW) (hm.inter ho)
    have hr : Transferred R u v F G (W \ A) := by
      refine ih _ ?_ (Set.sdiff_subset.trans hsW) (hm.diff ho)
      intro x hx
      obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hw hx.1)
      rcases Finset.mem_insert.mp hy with he | he
      · subst y
        exact (hx.2 hxy).elim
      · exact Set.mem_iUnion₂.mpr ⟨y,he,hxy⟩
    have h' := Transferred.union R u v hl hr
      (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2) (hm.diff ho) hs
    rwa [Set.inter_union_sdiff] at h'

theorem support_transfer (hF : Integrable F) (hs : Function.support F ⊆ v.realSupport)
    (h : ∀ z (hz : z ∈ u.realSupport), ∀ᶠ w in 𝓝 z,
      G w = ∑ᶠ a, pullValue R u v (u.inside hz) a F w) :
    Integrable (fun z => u.realWeight z * G z) ∧
    Integrable (fun w => realMass R v.target u w * F w) ∧
    (∫ z, u.realWeight z * G z) = ∫ w, realMass R v.target u w * F w := by
  have H : Transferred R u v F G u.realSupport := by
    apply finite_transfer R u v hs
    intro z hz
    refine ⟨_,(good_near R u.target v (z := z) (u.inside hz)).and (h z hz),?_⟩
    exact fun _ hW hS hM => local_transfer R u v (u.inside hz) hS hM
      (fun _ h => (hW h).1) hF hs (fun _ h => (hW h).2)
  have hl : u.realSupport.indicator (fun z => u.realWeight z * G z) =
      (fun z => u.realWeight z * G z) := by
    funext z
    by_cases h : z ∈ u.realSupport
    · exact Set.indicator_of_mem h _
    rw [Set.indicator_of_notMem h]
    rw [show u.realWeight z = 0 from Classical.byContradiction fun hn => h (u.supportReal hn)]
    rw [zero_mul]
  have hr : (fun w => realMass R v.target u w * F w) =
      (fun w => back R u v.target u.realSupport w * F w) := by
    funext w
    by_cases h : F w = 0
    · rw [h,mul_zero,mul_zero]
    rw [back_full R u v.target (v.inside (hs h))]
  rw [hr]
  have h₁ := H.source.integrable_indicator u.compactReal.measurableSet
  rw [hl] at h₁
  refine ⟨h₁,H.target,?_⟩
  rw [← hl,integral_indicator u.compactReal.measurableSet,H.integral]

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
