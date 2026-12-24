import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairMoment
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DeckParabolicCharacterization
import Papers.WP.Proof.Local.GenuineCutModuli.ActualMixedPeripheralLength
import Papers.WP.Proof.Geometry.HyperbolicClassification

/-! Thresholds for the same peripheral pairs are closed on every length face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier

variable {G : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem G.val n} {L : Fin n → ℝ}

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel.Axial.Classification

theorem continuous_pair_word (ρ : BorderedWP.MarkedRepresentation P L)
    (c : Deck G.val) (h : physicalLength (ρ.val.hom c) ≠ 0) :
    Continuous (fun σ : BorderedWP.MarkedRepresentation P L =>
      physicalLength (σ.val.hom c)) := by
  have ha (σ : BorderedWP.MarkedRepresentation P L) : IsAxial (σ.val.hom c) := by
    have hne : σ.val.hom c ≠ 1 := by
      intro he
      have h1 := σ.property.faithful (he.trans σ.val.hom.map_one.symm)
      apply h
      simp [h1, physicalLength]
    by_contra hax
    have hp := (parabolic_iff_not_axial_of_deck (BorderedWP.markedImage σ)
      (σ.val.hom c) ⟨c, rfl⟩ hne).mpr hax
    exact h (original_physicalLength_of_parabolic
      ((ρ.property.cusps c).mpr ((σ.property.cusps c).mp hp)))
  have hlen (σ : BorderedWP.MarkedRepresentation P L) :
      physicalLength (σ.val.hom c) = 2 * Real.arcosh (originalAbsoluteTrace (σ.val.hom c) / 2) := by
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (σ.val.hom c)
    rw [← hA, originalAbsoluteTrace_project]
    exact translationLength_eq_arcosh A ((isAxial_mk_iff A).mp (hA.symm ▸ ha σ))
  have he : Continuous (fun ρ : Representation G => ρ.hom c) :=
    (continuous_apply c).comp continuous_induced_dom
  rw [funext hlen]
  exact continuous_const.mul (Real.continuousOn_arcosh.comp_continuous
    ((continuous_originalAbsoluteTrace.comp (he.comp continuous_subtype_val)).div_const 2)
    (fun σ => show 1 ≤ originalAbsoluteTrace (σ.val.hom c) / 2 from by
      linarith [original_abs_trace_gt_two_of_axial (ha σ)]))

theorem upperSemicontinuous_pairMoment (i j : Fin n) :
    UpperSemicontinuous (pairMoment (P := P) (L := L) i j) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro t
  have hq : Topology.IsQuotientMap (BorderedWP.toModuli (P := P) (L := L)) :=
    isQuotientMap_quot_mk
  apply hq.1.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  intro ρ hρ
  change pairMoment i j (BorderedWP.toModuli ρ) < t at hρ
  rcases le_or_gt t 1 with ht | ht
  · obtain ⟨a, b, ha, hb, hn, h⟩ := (pairMoment_lt i j ρ ht).mp hρ
    have hc := continuous_pair_word ρ (b * a) hn
    filter_upwards [hc.continuousAt.eventually_ne hn,
      ((hc.pow 2).div_const 2).continuousAt.eventually (gt_mem_nhds h)] with σ hs hs'
    exact (pairMoment_lt i j σ ht).mpr ⟨a, b, ha, hb, hs, hs'⟩
  · exact Filter.Eventually.of_forall fun σ =>
      lt_of_le_of_lt (pairMoment_bounds i j (BorderedWP.toModuli σ)).2 ht

theorem measurable_pairMoment (i j : Fin n) :
    Measurable (pairMoment (P := P) (L := L) i j) :=
  (upperSemicontinuous_pairMoment i j).measurable

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
