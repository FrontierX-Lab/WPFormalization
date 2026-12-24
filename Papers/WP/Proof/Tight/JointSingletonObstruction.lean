import Papers.WP.Proof.Tight.JointCuspUnique
import Papers.WP.Proof.Tight.JointPantsLeaf
/-! One fillable cusp on the actual jointly labelled surface. The orbit
test detects exactly the new competitors and has no multiplicity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.SingletonObstruction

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
open TightMoments CuspOrbit WP.V5.Stage1.CoherentLift
open Protected CuspDefect PantsCollapse
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g p : ℕ}

set_option maxHeartbeats 900000 in
-- Normalize the marked class in the same frame as the actual orbit readout.
theorem exists_hit (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j)
    (Slices : ClassicalBorderedSlices W₀)
    (he : ∀ g n (st : Stable g n) A hA, (Slices.typeSource g n st).toOriginal A hA =
      (actualWPStableModuliEquiv g n A st hA).symm)
    (f : Fin p → actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞)
    (hf : ∀ i, ReadsOrbit g i W₀ Slices hs L hL (f i))
    (X : actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)))
    (hX : X ∈ obstruction g (p + 1) (Fin.append L (fun _ => 0)) p) :
    ∃ i, f i X ≠ 0 := by
  let A := Fin.append L (fun _ : Fin 1 => 0)
  let hg := with_cusp_stable g hs
  let hA := CuspOrbit.extended_nonneg L hL
  let P := actualWPPeripheral g (p + 1) hg
  let M := ((W₀).typeData g (p + 1) hg).markingGroup
  let x := marking g (p + 1) A X
  have hx : BorderedWP.forgetMarking P A x = actualWPStableModuliEquiv g (p + 1) A hg hA X :=
    (exists_marking g (p + 1) hg A hA).choose_spec.2 X
  obtain ⟨i, c, ht, hn, hc, _⟩ := obstruction_interior hs L 0 X hX
  have hw := (projection_eq_capped (p := p) (k := 1) P c.val (boundary P i.castSucc).val).mp hc
  obtain ⟨T, j, hT, h₁⟩ := hf i
  let R := ((W₀).typeData g (p + 1) hg).reference
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  refine ⟨i, ?_⟩
  rw [h₁, comp_apply, he, MeasurableEquiv.symm_symm]
  have ha := collapse P i (T.axis (j 0)).deck (orbit_words g i P l T j hT)
  intro hz
  apply PantsLeaf.test_nonzero l P T M i (T.axis (j 0)) (T.simple (j 0)) ha x c hn hw ht.2
  exact (congrArg (referenceOrbitLengthTest M (T.axis (j 0)).deck (CuspOrbit.test i L)) hx).trans hz

theorem exact_count (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j)
    (Slices : ClassicalBorderedSlices W₀)
    (he : ∀ g n (st : Stable g n) A hA, (Slices.typeSource g n st).toOriginal A hA =
      (actualWPStableModuliEquiv g n A st hA).symm)
    (f : Fin p → actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞)
    (hf : ∀ i, ReadsOrbit g i W₀ Slices hs L hL (f i))
    (X : actualWPModuli g (p + 1) (Fin.append L (fun _ => 0))) :
    (∑ i, f i X) =
      (obstruction g (p + 1) (Fin.append L (fun _ => 0)) p).indicator (fun _ => 1) X := by
  by_cases hX : X ∈ obstruction g (p + 1) (Fin.append L (fun _ => 0)) p
  · rw [indicator_of_mem hX]
    obtain ⟨i, hi⟩ := exists_hit hs L hL Slices he f hf X hX
    rcases CuspUnique.joint_sum hs L hL f ⟨Slices, hf⟩ X with h|h
    · have hle := Finset.single_le_sum (f := fun i => f i X)
        (fun _ _ => zero_le) (Finset.mem_univ i)
      exact (hi (le_antisymm (hle.trans_eq h) (zero_le))).elim
    exact h
  rw [indicator_of_notMem hX]
  rw [obstruction_eq g L (region_eq hs L 1), mem_compl_iff, not_not] at hX
  exact Finset.sum_eq_zero (fun i _ => reads_zero g hs i L hL Slices he (f i) (hf i) X hX)

theorem obstruction_integral (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j) :
    ObstructionIntegral g p 0 L := by
  obtain ⟨Slices, hS⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  have h : ∀ i : Fin p, ∃ f : actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞,
      ReadsOrbit g i W₀ Slices hs L hL f ∧ Measurable f ∧
      (∫⁻ X, f X ∂actualWPModuliMeasure g (p + 1) (Fin.append L (fun _ => 0))) =
        ENNReal.ofReal (CuspOrbit.kernel g i jointTheory L) := by
    intro i
    let hg := with_cusp_stable g hs
    let R := ((W₀).typeData g (p + 1) hg).reference
    let l := classicalLift (Deck R.val) R.val.property.2
    let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
    let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
    let A := Fin.append L (fun _ : Fin 1 => 0)
    let b : LengthFace (p + 1) {j | A j = 0} :=
      ⟨A, fun j => ⟨fun h => h, fun h => lt_of_le_of_ne (extended_nonneg L hL j) (Ne.symm h)⟩⟩
    exact orbit_of_fibre g i W₀ Slices hs L hL b rfl l rfl
      (exists_positive_singleton_orbit_integral W₀ Slices (CuspOrbit.cut g i)
        (CuspOrbit.stable g i hs) hg
        (CuspOrbit.connected g i) (CuspOrbit.euler g i) l b)
  choose f hf hm hu using h
  exact integral_of_counts g hs L hL f hm hu (Filter.Eventually.of_forall
    (exact_count hs L hL Slices (fun a b st A hA => (hS a b st A hA).2) f hf))

open WP.TightMoments.StringFlow Finset

theorem none_volume (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    tightVolume jointTightRegions g p 0 L (fun _ => 0) = physical jointTheory g 0 L := by
  rw [joint_unfilled_volume, physical_zero]
  exact Geometry.wpVolume_eq_boundaryVolumeModel jointTheory jointGeometry g p L hs hL

theorem one_volume (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    tightVolume jointTightRegions g p 1 L (fun _ => 0) = physical jointTheory g 1 L := by
  have he := obstruction_integral hs L hL
  unfold ObstructionIntegral at he
  rw [eq_sub_of_add_eq (tight_step hs L hL 0), he, physical_succ jointTheory g 0 hs,
    physical_suffix, none_volume (with_cusp_stable g hs) _ (append_nonneg L hL 1)]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_of_le (hL i), intervalIntegral.integral_of_le (hL i)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [Nat.zero_sub, none_volume hs _ (replace_nonneg L hL i t ht.1.le)]

theorem one_coefficient (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    tightVolume jointTightRegions g p 1 L (fun _ => 0) /
      ((2 * Real.pi ^ 2 : ℝ) ^ (dimension g p + 1) * ((1 : ℕ).factorial : ℝ)) =
      realCoeff (momentTightG jointTheory g p L) 1 := by
  rw [one_volume hs L hL, physical_coefficient]
  field_simp

end WP.V5.GenuineChildCut.SingletonObstruction
end
