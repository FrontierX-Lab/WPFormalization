import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalOrbits

/-! Unfold each actual McShane orbit using the corresponding stabilizer weight. -/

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

open MulAction

variable (w : S.Words)

theorem word_subgroup_weight :
    ∃ v : S.X → ℝ≥0∞, Measurable v ∧
      ∀ x : S.X, (∑' h : stabilizer S.G w, v (h • x)) = 1 := by
  obtain ⟨v,hv,he,_⟩ := measuredOrbitCharts_exists_subgroup_weight S.μ S.ν S.proj
    S.section_exists.choose S.measurable_proj S.section_exists.choose_spec.1
    S.section_exists.choose_spec.2 S.orbit S.preserving S.measured (stabilizer S.G w)
  exact ⟨v,hv,he⟩

def wordMass (f : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x : S.X, f (readWords x w) * (word_subgroup_weight w).choose x ∂S.μ

theorem wordMass_eq {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, wordSeries w f (S.section_exists.choose q) ∂S.ν) = wordMass w f := by
  refine measuredOrbitCharts_lintegral_coset_weight S.μ S.ν S.proj S.section_exists.choose
    S.measurable_proj S.section_exists.choose_spec.1 S.section_exists.choose_spec.2 S.orbit
    S.preserving S.measured (stabilizer S.G w) (fun x => f (readWords x w)) _
    (hf.comp (word_pair_measurable w)) (word_subgroup_weight w).choose_spec.1 ?_
    (word_subgroup_weight w).choose_spec.2
  intro h x
  have hh : (h.val)⁻¹ • w = w :=
    mem_stabilizer_iff.mp ((stabilizer S.G w).inv_mem h.property)
  have he := readWords_move (S := S) x (h.val)⁻¹ w
  rw [inv_inv,hh] at he
  exact congrArg f he

theorem wordSeries_measurable {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (wordSeries w f) := by
  let H := stabilizer S.G w
  let _ : Countable (S.G ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  exact Measurable.tsum fun c : S.G ⧸ H =>
    (hf.comp (word_pair_measurable w)).comp (S.preserving c.out⁻¹).measurable

def physicalOrbitMass (U : Set S.Words) (f : ℝ × ℝ → ℝ≥0∞) :=
  ∑' v : physicalOrbits U, wordMass (seedWord v) f

theorem physicalOrbitMass_eq (U : Set S.Words) (hU : ∀ {p}, p ∈ U → orbit S.G p ⊆ U)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, physicalWordSum U f (S.section_exists.choose q) ∂S.ν) =
      physicalOrbitMass U f := by
  let _ := physicalOrbits_countable U
  simp_rw [partition_words U hU]
  refine (lintegral_tsum (μ := S.ν) (fun v : physicalOrbits U =>
    ((wordSeries_measurable (seedWord v) hf).comp
      S.section_exists.choose_spec.1).aemeasurable)).trans ?_
  exact tsum_congr fun v => wordMass_eq (seedWord v) hf

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
