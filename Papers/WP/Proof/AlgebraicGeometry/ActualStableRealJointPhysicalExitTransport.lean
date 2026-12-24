import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitPlacement

/-! Transport the actual orbit to the full measured child. No word census hypotheses remain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

open MulAction OrderTrace
variable (hS : ∀ j, 0 < S.L j) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)


open Leading.Fixed.Trinion

local notation "C₀" => census hS hd i σ

variable {L : List ℝ} (B : BoundaryList S i L) (j : Other L)

theorem exterior_word_integral (v : exitOrbits hS hd i σ)
    (hv : targetLabel hS hd i σ v = B.get j)
    (q : ℝ → ℝ≥0∞) (hq : Measurable q) :
    AEMeasurable (fun t => q t * (exterior S.g j.val L t).content) Leading.ray ∧
    wordMass (seedWord v) (fun z => q z.2) =
      ∫⁻ t, q t * (exterior S.g j.val L t).content ∂Leading.ray := by
  let e := (seedWord_mem v).choose
  have he : (C₀).edgeCode e = seedWord v := (seedWord_mem v).choose_spec
  have hl : (C₀).destination e = (B.get j).val := congrArg Subtype.val hv
  obtain ⟨A⟩ := placement_at hS hd i σ B j e hl
  rw [← he]
  exact (A.cut measurable_snd (edge_actual hS hd i σ e)).transport q hq _
    (word_subgroup_weight _).choose_spec.1 (word_subgroup_weight _).choose_spec.2

def exitDensity (g : ℕ) (x : ℝ) (L : List ℝ) (j : Other L) (t : ℝ) :=
  ENNReal.ofReal (fourMarkedNormalizedGap x L[j.val]! t) * (exterior g j.val L t).content

theorem destinationFibre_transport :
    AEMeasurable (exitDensity S.g (S.L i) L j) Leading.ray ∧
    destinationFibre hS hd i σ (B.get j) =
      ∫⁻ t, exitDensity S.g (S.L i) L j t ∂Leading.ray := by
  obtain ⟨v,hv⟩ := targetLabel_surjective hS hd i σ (B.get j)
  rw [← hv,destinationFibre_eq,destinationMass,hv,B.length_eq]
  exact exterior_word_integral hS hd i σ B j v hv _
    (fourMarkedNormalizedGap_measurable _ _).ennreal_ofReal

theorem destinationFibre_child :
    (destinationFibre hS hd i σ (B.get j)).toReal =
      oneCutVolume S.g (S.L i) L ⟨j.val,Finset.mem_range.mp j.property⟩ := by
  obtain ⟨hm,he⟩ := destinationFibre_transport hS hd i σ B j
  have hf := destinationFibre_finite hS hd i σ (B.get j)
  rw [he] at hf
  rw [he,← integral_toReal hm (ae_lt_top' hm hf),oneCutVolume]
  apply integral_congr_ae
  filter_upwards [ray_pos] with t ht
  simp only [exitDensity,exterior,Description.content,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_ofReal (physicalGap_pos (hS i) _ _).le,
    getElem!_pos L j.val (Finset.mem_range.mp j.property),List.get_eq_getElem]
  ring


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
