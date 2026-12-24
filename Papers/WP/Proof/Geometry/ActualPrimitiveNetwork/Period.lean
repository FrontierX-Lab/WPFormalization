import Papers.WP.Proof.Geometry.ActualConvexBoundaryStabilizers
import Papers.WP.Proof.Geometry.HyperbolicPrimitivePeriod

/-! Qualitative original primitive-line facts. No simplicity or uniform
self-intersection estimate is assumed. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.PrimitiveNetwork
open Set WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.HyperbolicPacking

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]

/-- Every given actual primitive axis has an actual full-line SL frame.
Only its range is identified; its original parametrization is retained. -/
theorem raw_axis_frame (u : PrimitiveAxis (DeckGroup Γ) univ) :
    ∃ P : SL(2, ℝ), range u.axis = range (conjugateAxis P) := by
  let g : Γ := (deckEquiv Γ).symm u.deck
  have hd : u.deck = deckEquiv Γ g := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hg := representedAxis_hyperbolic Γ u g hd
  exact ⟨conjugator g hg, representedAxis_range_eq Γ u g hg hd⟩

variable [DiscreteTopology Γ]

/-- A deck map preserving this whole primitive line cannot identify two
DISTINCT parameters inside its original half-open primitive period. Self
crossings therefore come only from genuinely different lifted lines. -/
theorem preserved_line_parameter_eq (u : PrimitiveAxis (DeckGroup Γ) univ)
    (g : Γ) (s t : ℝ) (hs : s ∈ Ico 0 u.period) (ht : t ∈ Ico 0 u.period)
    (hpres : ∀ r, (g : SL(2, ℝ)) • u.axis r ∈ range u.axis)
    (he : (g : SL(2, ℝ)) • u.axis s = u.axis t) : s = t := by
  obtain ⟨q, hq⟩ := ConvexDomain.shift_of_line_preserved Γ u.axis u.isometry g hpres
  have hper := Periods.projected_periodic_of_mem_shifts Γ u.axis
    (show q ∈ Periods.shifts Γ u.axis from ⟨g, hq⟩)
  obtain ⟨n, hn⟩ := (primitiveAxis_periodic_iff Γ u q).mp hper
  have hst : s + q = t := u.isometry.injective ((hq s).symm.trans he)
  have hnu : (n : ℝ) < 1 := by
    have hmul : (n : ℝ) * u.period < u.period := by nlinarith [hs.1, ht.2]
    nlinarith [u.period_pos]
  have hnl : (-1 : ℝ) < n := by
    have hmul : -u.period < (n : ℝ) * u.period := by nlinarith [hs.2, ht.1]
    nlinarith [u.period_pos]
  have hn0 : n = 0 := by
    have hu : n < 1 := by exact_mod_cast hnu
    have hl : -1 < n := by exact_mod_cast hnl
    omega
  have hq0 : q = 0 := by simpa only [hn0, Int.cast_zero, zero_mul] using hn
  simpa only [hq0, add_zero] using hst

end WP.V5.Stage1.PrimitiveNetwork
