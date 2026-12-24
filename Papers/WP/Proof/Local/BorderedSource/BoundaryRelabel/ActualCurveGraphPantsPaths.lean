import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualStraightenedMarkingWP
import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferencePantsExtendSimpleCut

/-! Lifting a path of disjoint original curves to full measured pants charts. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.Statements WP.V5.GenuineChildCut

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

/-- A primitive original geodesic whose projection is simple over one period. -/
abbrev ActualSimpleOriginalCurve (Γ : SurfaceGroup) :=
  {a : PSLAxis Γ // InjOn (projection Γ ∘ a.axis) (Ico 0 a.period)}

/-- An edge in the actual curve graph belongs to an actual full reference
pants system containing both original based axes. -/
theorem exists_actual_reference_pants_containing_curve_edge
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hRank : 2 ≤ pantsDimension g n) (D : ReferencePants R P g)
    (b c : ActualSimpleOriginalCurve R.val)
    (hDisjoint : Disjoint (curveTrace b.val) (curveTrace c.val)) :
    ∃ E : ReferencePants R P g, (∃ i, E.axis i = b.val) ∧ (∃ j, E.axis j = c.val) := by
  let f : Fin 2 → PSLAxis R.val := Fin.cases b.val (fun _ => c.val)
  have hf : IsSimpleCut R.val f := by
    constructor
    · intro i
      fin_cases i
      · exact b.property
      · exact c.property
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hDisjoint
      · exact hDisjoint.symm
      · exact (hij rfl).elim
  let ι : Fin 2 ↪ Fin (pantsDimension g n) := Fin.castLEEmb hRank
  obtain ⟨E,hD,_⟩ := exists_actual_reference_pants_extending_simple_cut R l P D f hf ι
  exact ⟨E,⟨ι 0,hD 0⟩,⟨ι 1,hD 1⟩⟩

/-- A path along disjoint original simple curves lifts to measured pants paths,
provided the chart fibres containing each fixed shared cuff are connected. -/
theorem actual_pants_paths_of_disjoint_curve_path
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hRank : 2 ≤ pantsDimension g n)
    (hCharts : ∀ D : ReferencePants R P g, Nonempty (MeasurablePhysicalFNCoordinates D L))
    (hCommon : ∀ (a : ActualSimpleOriginalCurve R.val) (C₀ C₁ : OriginalMarkedPantsChart P g L),
      (∃ i, curveTrace (C₀.1.axis i) = curveTrace a.val) →
      (∃ j, curveTrace (C₁.1.axis j) = curveTrace a.val) →
      Relation.ReflTransGen OriginalUnorderedPantsMeasureMove C₀ C₁)
    {a b : ActualSimpleOriginalCurve R.val}
    (hPath : Relation.ReflTransGen (fun x y : ActualSimpleOriginalCurve R.val =>
      Disjoint (curveTrace x.val) (curveTrace y.val)) a b)
    (C₀ C₁ : OriginalMarkedPantsChart P g L)
    (hStart : ∃ i, curveTrace (C₀.1.axis i) = curveTrace a.val)
    (hEnd : ∃ j, curveTrace (C₁.1.axis j) = curveTrace b.val) :
    Relation.ReflTransGen OriginalUnorderedPantsMeasureMove C₀ C₁ := by
  induction hPath generalizing C₁ with
  | refl => exact hCommon a C₀ C₁ hStart hEnd
  | @tail b c _ hDisjoint ih =>
    obtain ⟨D,⟨i,hi⟩,⟨j,hj⟩⟩ :=
      exists_actual_reference_pants_containing_curve_edge l hRank C₀.1 b c hDisjoint
    obtain ⟨F⟩ := hCharts D
    let C : OriginalMarkedPantsChart P g L := ⟨D,F⟩
    have hB : ∃ i, curveTrace (C.1.axis i) = curveTrace b.val :=
      ⟨i,congrArg curveTrace hi⟩
    have hC : ∃ j, curveTrace (C.1.axis j) = curveTrace c.val :=
      ⟨j,congrArg curveTrace hj⟩
    exact (ih C hB).trans (hCommon c C C₁ hC hEnd)

/-- Surfaces with no interior cuff have exactly one unordered pants chart
up to the change of representatives used by the physical measure path. -/
theorem actual_rank_zero_pants_measured_path
    (hRank : pantsDimension g n = 0) (C₀ C₁ : OriginalMarkedPantsChart P g L) :
    Relation.ReflTransGen OriginalUnorderedPantsMeasureMove C₀ C₁ := by
  apply Relation.ReflTransGen.single
  refine Or.inr ⟨Equiv.refl (Fin (pantsDimension g n)),fun i => ?_⟩
  exact (Nat.not_lt_zero i.val (hRank ▸ i.isLt)).elim

end WP.V5.BoundaryRelabelProposal
