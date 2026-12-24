import Papers.WP.Proof.Local.GenuineCutModuli.ActualPantsStarUnitLeaves

/-! The full product of the actual component laws equals its central marginal. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.RandomGeometry WP.V5.GenuineChildCut WP.V5.SourceCuspLabels
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w z

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H} {hc : CompleteAmbient Ambient}
  {SB : SourceBundle Ambient hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (o : PantsStarOrbit T g n r) (x : PositiveLengths r)

local notation "D" => T.cut o.val
local notation "c₀" => (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (r+1))
local notation "LL" c:max => (D).boundaryLengths x.val c
local notation "Q" c:max => G.Moduli ((D).genus c) ((D).boundaryCount c) (LL c)
local notation "μ" c:max => G.wpMeasure ((D).genus c) ((D).boundaryCount c) (LL c)

/-- Any number of unit point masses can be removed from a finite product. -/
theorem pi_unit_factors_equivalence {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)] (m : ∀ i, Measure (Y i))
    [∀ i, IsFiniteMeasure (m i)] (j : ι)
    (hu : ∀ i, i ≠ j → Subsingleton (Y i) ∧ m i univ = 1) :
    ∃ e : (∀ i, Y i) ≃ᵐ Y j, (∀ y, e y = y j) ∧
      MeasurePreserving e (Measure.pi m) (m j) := by
  classical
  have hn (i : ι) (h : i ≠ j) : Nonempty (Y i) := by
    by_contra he
    have hz : (univ : Set (Y i)) = ∅ := Set.eq_empty_of_forall_notMem fun y _ => he ⟨y⟩
    have := (hu i h).2
    rw [hz,measure_empty] at this
    exact zero_ne_one this
  let s (y : Y j) (i : ι) : Y i :=
    if h : i = j then h.symm ▸ y else Classical.choice (hn i h)
  have hs (y : Y j) : s y j = y := by simp [s]
  have hr (y : ∀ i, Y i) : s (y j) = y := by
    funext i
    by_cases h : i = j
    · subst i; exact hs _
    · exact (hu i h).1.elim _ _
  have hm : Measurable s := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases h : i = j
    · subst i
      simp only [hs]
      exact measurable_id
    · simp only [s,dite_eq_right h]
      exact measurable_const
  let e : (∀ i, Y i) ≃ᵐ Y j :=
    ⟨⟨eval j,s,hr,hs⟩,measurable_pi_apply j,hm⟩
  refine ⟨e,fun _ => rfl,e.measurable,?_⟩
  change (Measure.pi m).map (eval j) = _
  rw [Measure.pi_map_eval]
  have hp : (∏ i ∈ Finset.univ.erase j, m i univ) = 1 :=
    Finset.prod_eq_one fun i hi => (hu i (Finset.mem_erase.mp hi).1).2
  rw [hp,one_smul]

include W₀ Slices in
theorem original_star_central_measure_equivalence :
    ∃ e : PieceTuple (G := G) (D) x.val ≃ᵐ Q c₀, (∀ y, e y = y c₀) ∧
      MeasurePreserving e (pieceWP (G := G) (D) x.val) (μ c₀) := by
  let _ (c : Fin (D).components) : IsFiniteMeasure (μ c) :=
    ⟨lt_top_iff_ne_top.mpr (G.finite_volume _ _ _ (T.cut_stable o.val c)
      (cutLengthFace (D) x c).nonnegative)⟩
  exact pi_unit_factors_equivalence (fun c => μ c) c₀
    (original_pants_star_unit_leaves W₀ Slices o x)

end WP.V5.Stage1.LiteralCutTransplant
