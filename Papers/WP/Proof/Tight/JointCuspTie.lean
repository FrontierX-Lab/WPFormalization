import Papers.WP.Proof.Tight.JointCuspChoice
import Papers.WP.Proof.Tight.JointCuspCrossing

/-! The tie event for the selected cuff and any crossing re-marking
has zero physical measure. A translation along the twist line reduces
the full FN measure claim to a one-dimensional finite set. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspTie

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP WP.External WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.CutTree
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open CuspChoice

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {M : GeometricMarkingGroup P} {E : ReferencePants R P g} {L : Fin n → ℝ}
  (C : MeasurablePhysicalFNCoordinates E L) (B : BorderedWP.InversePrecompositionAction P L M)
  (i : Fin (pantsDimension g n))

local notation "X" => BorderedWP.MarkedClass P L
local notation "K" => MappingClass P M
local notation "H" => referenceOrderedTupleStabilizer M (fun _ : Fin 1 => (E.axis i).deck)

def line (t : ℝ) : FNCoordinateSpace g n :=
  (0, fun j => if j = i then t else 0)

lemma line_add (s t : ℝ) : line i (s + t) = line i s + line i t := by
  refine Prod.ext (by simp [line]) ?_
  funext j
  by_cases h : j = i <;> simp [line, h]

lemma line_measurable : Measurable (line i) := by
  refine measurable_const.prodMk (measurable_pi_iff.mpr ?_)
  intro j
  by_cases h : j = i
  · simp only [h, ↓reduceIte]
    exact measurable_id
  · simp [h]

theorem null (S : Set (FNCoordinateSpace g n)) (hS : MeasurableSet S)
    (h : ∀ p ∈ S, Set.Finite {t : ℝ | p + line i t ∈ S}) :
    volume S = 0 := by
  have hf (p : FNCoordinateSpace g n) : Set.Finite {t : ℝ | p + line i t ∈ S} := by
    by_cases h₀ : ∃ a, p + line i a ∈ S
    · obtain ⟨a, ha⟩ := h₀
      have hi : Injective (fun t : ℝ => t - a) := fun _ _ he => sub_left_inj.mp he
      apply ((h _ ha).preimage hi.injOn).subset
      intro t ht
      change p + line i a + line i (t - a) ∈ S
      rwa [add_assoc, ← line_add, show a + (t - a) = t by ring]
    exact Set.finite_empty.subset fun t ht => (h₀ ⟨t, ht⟩).elim
  have he : ∀ᵐ p : FNCoordinateSpace g n, ∀ᵐ t : ℝ, p + line i t ∉ S := by
    apply Filter.Eventually.of_forall
    intro p
    rw [ae_iff]
    simpa using (hf p).countable.measure_zero (volume : Measure ℝ)
  have hm : MeasurableSet {x : FNCoordinateSpace g n × ℝ | x.1 + line i x.2 ∉ S} :=
    (hS.preimage (measurable_fst.add ((line_measurable i).comp measurable_snd))).compl
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm (p := fun p t => p + line i t ∉ S) hm).mp he).exists
  have hpre : volume ((fun p => p + line i t) ⁻¹' S) = volume S :=
    by
      simp_rw [add_comm _ (line i t)]
      exact (measurePreserving_add_left (volume.prod volume) (line i t)).measure_preimage
        hS.nullMeasurableSet
  rw [← hpre]
  rw [ae_iff] at ht
  simp only [not_not] at ht
  exact ht

def twist (x : X) (t : ℝ) : X :=
  C.chart.symm (borderedFNTwistCoordinate i (C.chart x) t)

lemma twist_radius (x : X) (t : ℝ) :
    radius C i (twist C i x t) = radius C i x := by
  rw [radius, twist, C.chart.apply_symm_apply]
  rfl

theorem chart_null (S : Set X) (hS : MeasurableSet S)
    (h : ∀ x ∈ S, Set.Finite {t : ℝ | twist C i x t ∈ S}) :
    C.measure S = 0 := by
  let f : X → FNCoordinateSpace g n := Subtype.val ∘ C.chart
  have hf : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe (fnPositiveCone_open g n).measurableSet).comp
      C.chart.measurableEmbedding
  have hmap : C.measure.map f = volume.restrict (fnPositiveCone g n) := by
    rw [MeasurablePhysicalFNCoordinates.measure, Measure.map_map hf.measurable
      C.chart.symm.measurable]
    have he : f ∘ C.chart.symm = Subtype.val := funext fun q =>
      congrArg Subtype.val (C.chart.apply_symm_apply q)
    rw [he, positiveCoordinateMeasure_map]
  have ht (x : X) (t : ℝ) : f (twist C i x t) = f x + line i t := by
    dsimp only [f, twist, Function.comp_apply]
    rw [C.chart.apply_symm_apply]
    exact Prod.ext (add_zero _).symm rfl
  have hn : volume (f '' S) = 0 := by
    apply null i _ (hf.measurableSet_image.mpr hS)
    rintro _ ⟨x, hx, rfl⟩
    apply (h x hx).subset
    intro t htx
    change f x + line i t ∈ f '' S at htx
    rw [← ht] at htx
    obtain ⟨y, hy, he⟩ := htx
    change twist C i x t ∈ S
    rwa [← hf.injective he]
  have he := Measure.restrict_le_self (μ := volume) (s := fnPositiveCone g n) (f '' S)
  rw [← hmap, Measure.map_apply hf.measurable (hf.measurableSet_image.mpr hS),
    preimage_image_eq _ hf.injective, hn] at he
  exact le_bot_iff.mp he

lemma read_length (c : K ⧸ H) (d : M.geometricAut) (hd : mappingClassOf P M d = c.out)
    (ρ : BorderedWP.MarkedRepresentation P L) :
    radius C i (move (E := E) B i c (BorderedWP.toMarkedClass ρ)) =
      physicalLength (ρ.val.hom (d.val (E.axis i).deck)) := by
  rw [radius, CuspChoice.move, ← hd, ← map_inv, BorderedWP.move,
    B.on_representatives, C.actualLength]
  rfl

set_option maxHeartbeats 1200000 in
-- The actual mixed-face representation is used on the full twist fibre.
lemma finite (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (hS : SeparatingPresentation.{0} (E.sides i))
    (c : K ⧸ H) (d : M.geometricAut) (hd : mappingClassOf P M d = c.out)
    (hc : CuspCrossing.Crosses (E.axis i) (E.sides i) (d.val (E.axis i).deck))
    (x : X) :
    Set.Finite {t : ℝ | radius C i (twist C i x t) =
      radius C i (move (E := E) B i c (twist C i x t))} := by
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep x
  have hx : BorderedWP.toMarkedClass ρ = x := hρ
  choose τ hτ using C.physicalTwists ρ i
  have hs (t) : ∃ F, SeparatingTwistRelation (E.sides i) ρ.val (τ t).val F t := by
    obtain ⟨F, h | h⟩ := hτ t
    · exact ⟨F, h.2⟩
    obtain ⟨S, _, h⟩ := h
    exact ⟨F, cut_side_readout_of_nonseparatingTwistRelation S ρ.val (τ t).val F t h⟩
  obtain ⟨A, hA⟩ := hs 0
  have hf := CuspCrossing.finite (E.axis i) (E.sides i) ρ (fun t => (τ t).val) A hA.1 hs
    l hS _ hc (fun t => CuspMinimum.axial B (τ t) (E.axis i) d) (radius C i x)
  apply hf.subset
  intro t ht
  have he : twist C i x t = BorderedWP.toMarkedClass (τ t) := by
    apply C.chart.injective
    rw [twist, C.chart.apply_symm_apply, ← hx, C.actualTwist _ _ _ _ (hτ t)]
  change radius C i (twist C i x t) = _ at ht
  rw [twist_radius, he, read_length C B i c d hd] at ht
  exact ht.symm

theorem distinct (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (hS : SeparatingPresentation.{0} (E.sides i))
    (c : K ⧸ H) (d : M.geometricAut) (hd : mappingClassOf P M d = c.out)
    (hc : CuspCrossing.Crosses (E.axis i) (E.sides i) (d.val (E.axis i).deck))
    (hm : Measurable (move (E := E) B i c)) :
    ∀ᵐ x ∂C.measure, radius C i x ≠ radius C i (move (E := E) B i c x) := by
  have hr : Measurable (radius C i) := (measurable_pi_apply i).comp
    (measurable_fst.comp (measurable_subtype_coe.comp C.chart.measurable))
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact chart_null C i _ (measurableSet_eq_fun hr (hr.comp hm))
    (fun x _ => finite C B i l hS c d hd hc x)

end WP.V5.GenuineChildCut.CuspTie
end
