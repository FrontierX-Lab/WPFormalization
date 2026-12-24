import Papers.WP.Proof.Tight.JointCuspPassage

/-! Orient the two ends of a lifted crossing interval consistently.
The short two-arc loop itself also keeps its exact based deck element. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspOrient
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open CuspPair CuspStraight CuspSecant

variable {Γ : SurfaceGroup} (a b : ActualSimpleOriginalCurve Γ)

def forward (d : Deck Γ) : ActualSimpleOriginalCurve Γ :=
  ⟨signedTranslatedPSLAxis a.val d false, by
    intro u hu v hv h
    change projection Γ (d • a.val.axis u) = projection Γ (d • a.val.axis v) at h
    rw [projection_smul, projection_smul] at h
    exact a.property hu hv h⟩

def backward (d : Deck Γ) : ActualSimpleOriginalCurve Γ :=
  ⟨signedTranslatedPSLAxis a.val d true, by
    intro u hu v hv h
    change projection Γ (d • a.val.axis (-u)) = projection Γ (d • a.val.axis (-v)) at h
    rw [projection_smul, projection_smul] at h
    let x := min (-u) (-v)
    have hx : -a.val.period < x := lt_min (neg_lt_neg hu.2) (neg_lt_neg hv.2)
    apply neg_injective
    exact CuspSecant.injective a x ⟨min_le_left _ _, by linarith [hu.1]⟩
      ⟨min_le_right _ _, by linarith [hv.1]⟩ h⟩

lemma trace (d : Deck Γ) :
    pslAxisTrace Γ (forward a d).val = pslAxisTrace Γ a.val :=
  pslAxisTrace_eq_of_conjugateOrInverse a.val _ ⟨d, Or.inl rfl⟩

lemma trace_rev (d : Deck Γ) :
    pslAxisTrace Γ (backward a d).val = pslAxisTrace Γ a.val :=
  pslAxisTrace_eq_of_conjugateOrInverse a.val _ ⟨d, Or.inr rfl⟩

theorem orient (d : Deck Γ) (u v : ℝ) (h : Clear b a u v ∨ Clear b a v u) :
    ∃ (z : ActualSimpleOriginalCurve Γ) (x y : ℝ), pslConjugateOrInverse b.val.deck z.val.deck ∧
      z.val.axis x = (d : PSL2) • b.val.axis u ∧ z.val.axis y = (d : PSL2) • b.val.axis v ∧
      Clear z a x y := by
  rcases h with h | h
  · refine ⟨forward b d, u, v, ⟨d, Or.inl rfl⟩, rfl, rfl, h.1, h.2.1, ?_⟩
    intro r hr
    change projection Γ (d • b.val.axis r) ∉ _
    rw [projection_smul]
    exact h.2.2 r hr
  refine ⟨backward b d, -u, -v, ⟨d, Or.inr rfl⟩, ?_, ?_, neg_lt_neg h.1, ?_, ?_⟩
  · change (d : PSL2) • b.val.axis (- -u) = _
    rw [neg_neg]
  · change (d : PSL2) • b.val.axis (- -v) = _
    rw [neg_neg]
  · change -v < -u + b.val.period
    linarith [h.2.1]
  intro r hr
  change projection Γ (d • b.val.axis (-r)) ∉ _
  rw [projection_smul]
  exact h.2.2 (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (ρ : MarkedRepresentation P L)
local notation "G" => markedImage ρ
local notation "π" => projection (G)

theorem loop (x y : ActualSimpleOriginalCurve (G))
    (s t u v : ℝ) (hst : s < t) (ht : t < s + x.val.period)
    (hy : Clear y x u v) (he : x.val.axis t = y.val.axis v)
    (d : Deck R.val) (hd : x.val.axis s = ρ.val.hom d • y.val.axis u) :
    Embedded d := by
  obtain ⟨U, hU, hU'⟩ := segment y u v hy.1 hy.2.1
  obtain ⟨V, hV, hV'⟩ := segment x s t hst ht
  have h : ∃ W : Path (y.val.axis v) (x.val.axis s),
      Injective ((π) ∘ W) ∧ range W ⊆ range x.val.axis := by
    rw [← he]
    refine ⟨V.symm, ?_, ?_⟩
    · intro p q hpq
      exact unitInterval.symmHomeomorph.injective (hV hpq)
    rintro _ ⟨r, rfl⟩
    exact image_subset_range _ _ (hV' (mem_range_self (unitInterval.symm r)))
  obtain ⟨W, hW, hW'⟩ := h
  apply CuspPair.read ρ (y.val.axis u) (y.val.axis v) (x.val.axis s) d hd
  refine ⟨U, W, hU, hW, ?_⟩
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  obtain ⟨r, hr, hr'⟩ := hU' (mem_range_self p)
  change (π) (W q) = (π) (U p) at hq
  change (π) (U p) = _ ∨ (π) (U p) = _
  rw [← hr'] at hq ⊢
  rcases hr.1.eq_or_lt with h | h
  · exact Or.inl (congrArg ((π) ∘ y.val.axis) h.symm)
  rcases hr.2.eq_or_lt with h' | h'
  · exact Or.inr (congrArg ((π) ∘ y.val.axis) h')
  exact (hy.2.2 r ⟨h, h'⟩ ⟨_, hW' (mem_range_self q), hq⟩).elim

end WP.V5.GenuineChildCut.CuspOrient
end
