import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalOpeningInnerTiles
import Papers.WP.Proof.RandomGeometry.V5BCNative.RawBlobDomain.RawAdmissible
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningHeadDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.SizeAtom

/-! Appendix O's angular comparison on the actual labeled WP chart.
BMZ's outgoing angles and BC's opposite corners use the same shape, with
opposite corners measured in the original cyclic order of BC (15). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.CyclicReroot WP.V5.Brownian.BC.OpeningHead

/-- BC's literal opposite-corner cell, with ordinary Lebesgue measure in
the two free coordinates at every inner vertex. -/
def openingCornerCell (θ : ℝ) (s : Shape) : Measure (Coordinates s) :=
  (angleVolume s).restrict {y | RawAdmissible s θ y}

private theorem openCorners_measurableSet (θ : ℝ) (s : Shape) :
    MeasurableSet {y | RawAdmissible s θ y} := by
  have hEq : {y | RawAdmissible s θ y} =
      (rawCoordinates s) ⁻¹' {x | StrictAdmissible θ s x} := by
    ext y
    change RawAdmissible s θ y ↔ StrictAdmissible θ s (rawCoordinates s y)
    simpa only [rawCoordinates_twice] using rawAdmissible_iff_strict s θ (rawCoordinates s y)
  rw [hEq]
  exact (measurableSet_strictAdmissible s θ).preimage (rawCoordinates s).measurable

/-- Complementing the outgoing angles and keeping the original cyclic
order sends one exact open BMZ polytope onto the BC corner polytope.
The affine isometry is measure preserving, including the one-edge cell. -/
theorem original_bmz_to_bc_angular_cell (s : Shape) (θ : ℝ) :
    MeasurePreserving (rawCoordinates s)
      ((angleVolume s).restrict {x | positiveBranchAngles θ s x}) (openingCornerCell θ s) := by
  have hPre : (rawCoordinates s) ⁻¹' {y | RawAdmissible s θ y} =
      {x | positiveBranchAngles θ s x} := by
    ext x
    exact (rawAdmissible_iff_strict s θ x).trans (positive_branch_angles_iff_strict s θ x).symm
  rw [← hPre]
  exact (rawCoordinates_measurePreserving s).restrict_preimage (openCorners_measurableSet θ s)

/-- The raw opposite-corner coordinates keep the same tree and labels. -/
def openingCornerTree (t : FiniteTree) : FiniteTree := ⟨t.1, rawCoordinates t.1 t.2⟩

theorem openingCornerTree_measurable : Measurable openingCornerTree := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  exact (WP.V5.BC.measurable_sigma_inclusion s).comp (rawCoordinates s).measurable

theorem openingCornerTree_twice (t : FiniteTree) : openingCornerTree (openingCornerTree t) = t := by
  rcases t with ⟨s, x⟩
  exact congrArg (Sigma.mk s) (rawCoordinates_twice s x)

/-- The sum of the original BC corner cells at fixed nonroot leaf count.
The label permutations are adjoined separately, as in both WP charts. -/
def openingCornerCellSum (N : ℕ) : Measure FiniteTree :=
  Measure.sum (fun s : Shape => if s.numLeaves = N then
    (openingCornerCell 0 s).map (Sigma.mk s) else 0)

theorem original_bmz_to_bc_fixed_cell_sum (N : ℕ) :
    (finiteCellSum N).map openingCornerTree = openingCornerCellSum N := by
  classical
  rw [finiteCellSum, Measure.map_sum openingCornerTree_measurable.aemeasurable, openingCornerCellSum]
  congr 1
  funext s
  split_ifs with hs
  · rw [Measure.map_map openingCornerTree_measurable (WP.V5.BC.measurable_sigma_inclusion s)]
    change (cellMeasure 0 s).map (Sigma.mk s ∘ rawCoordinates s) = _
    rw [← Measure.map_map (WP.V5.BC.measurable_sigma_inclusion s) (rawCoordinates s).measurable,
      ← positive_branch_angle_measure, (original_bmz_to_bc_angular_cell s 0).map_eq]
  · exact Measure.map_zero _

universe u v w
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.Joint

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N+2)}
  {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}

/-- The same actual labeled WP sample has the published BC corner law.
The factor is `2^(m-3)` for the paper's `m = N+2` punctures, exactly the
factor already used before the angular transformation. -/
theorem original_wp_bmz_bc_labelled_corner_law (D : ClassicalFiniteWPDictionary B N hs W F) :
    (G.wpMeasure 0 (N+2) (fun _ => 0)).map
        (fun X => (openingCornerTree (D.encode X).1, (D.encode X).2)) =
      ((2 : ℝ≥0∞) ^ (N+2-3)) • (openingCornerCellSum N).prod Measure.count := by
  let : IsFiniteMeasure (finiteCellSum N) := ⟨by
    rw [finiteCellSum_mass, ← Common.legacy_treeCoefficient]
    exact WP.V5.BC.treeCoefficient_lt_top 0 N⟩
  let r := Prod.map openingCornerTree (id : Equiv.Perm (Fin N) → Equiv.Perm (Fin N))
  have he : Measurable r := openingCornerTree_measurable.prodMap measurable_id
  change (G.wpMeasure 0 (N+2) (fun _ => 0)).map (r ∘ D.encode) = _
  have hExp : N+2-3 = N-1 := by omega
  rw [← Measure.map_map he D.measurable_encode, D.labelled_pushforward,
    Measure.map_smul _ he.aemeasurable, labelledCellSum, ← Measure.map_prod_map,
    original_bmz_to_bc_fixed_cell_sum, Measure.map_id, hExp, labelledChartConstant]
  · exact openingCornerTree_measurable
  · exact measurable_id

open WP.V5.Brownian WP.V5.Brownian.BC.CoefficientRoot

/-- The actual BC probability of a total leaf count, including the
incoming root leaf. These atoms come from the original continuous cells. -/
def openingTotalSizeProbability (θ : ℝ) (m : ℕ) : ℝ≥0∞ :=
  criticalTreeMeasure θ {t | t.1.numLeaves + 1 = m}

private theorem opening_mass_times_total_size_probability (θ : ℝ)
    (hθ : θ ∈ Icc 0 Real.pi) (j : ℕ) :
    ENNReal.ofReal (Fcrit θ) * openingTotalSizeProbability θ (j + 1) =
      ENNReal.ofReal xiCrit ^ j * treeCoefficient j θ := by
  unfold openingTotalSizeProbability
  simp only [Nat.add_right_cancel_iff, criticalTreeMeasure_nonrootSize]
  have hF : ENNReal.ofReal (Fcrit θ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (criticalF_native_pos θ hθ)).ne'
  rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hF ENNReal.ofReal_ne_top, one_mul]

/-- The exact first-vertex mixture of Appendix O and BC (30).
For `n = N+1`, the sum uses the total child leaf counts `j+1` and
`N-j+1`, so their total is `n+1`. Both degenerate size-one atoms vanish. -/
def sourceOpeningFirstDensity (N : ℕ) (p : Pair) : ℝ≥0∞ :=
  if 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < Real.pi then
    (ENNReal.ofReal (Fcrit 0) * openingTotalSizeProbability 0 (N+1))⁻¹ *
      ((ENNReal.ofReal (Fcrit p.1) * ENNReal.ofReal (Fcrit p.2)) *
        ∑ j ∈ Finset.range (N+1), openingTotalSizeProbability p.1 (j+1) *
          openingTotalSizeProbability p.2 (N-j+1))
  else 0

private theorem opening_treeCoefficient_of_negative (j : ℕ) {θ : ℝ} (hθ : θ < 0) :
    treeCoefficient j θ = 0 := by
  unfold treeCoefficient
  have hZero (s : Shape) :
      (if s.numLeaves = j then cellMeasure θ s univ else 0) = 0 := by
    have hSet : {x : Coordinates s | Admissible θ s x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hx
      have hnon := (WP.V5.BC.admissible_type_bounds θ s x
        ((legacy_admissible θ s x).mpr hx)).1
      exact (not_le_of_gt hθ) hnon
    simp [cellMeasure,hSet]
  simp only [hZero, tsum_zero]

private theorem opening_first_density_inside (N : ℕ) (p : Pair)
    (h : 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < Real.pi) :
    openingHeadDensity N p = sourceOpeningFirstDensity N p := by
  let w (j : ℕ) := ENNReal.ofReal xiCrit ^ j
  have h0 : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have ha : p.1 ∈ Icc 0 Real.pi := ⟨h.1.le, by linarith [h.2.1,h.2.2]⟩
  have hb : p.2 ∈ Icc 0 Real.pi := ⟨h.2.1.le, by linarith [h.1,h.2.2]⟩
  have hw₀ : w N ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr criticalXi_native_pos).ne'
  have hw₁ : w N ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hConv : (ENNReal.ofReal (Fcrit p.1) * ENNReal.ofReal (Fcrit p.2)) *
      (∑ j ∈ Finset.range (N+1), openingTotalSizeProbability p.1 (j+1) *
        openingTotalSizeProbability p.2 (N-j+1)) =
      w N * ∑ j ∈ Finset.range (N+1), treeCoefficient j p.1 * treeCoefficient (N-j) p.2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      _ = (ENNReal.ofReal (Fcrit p.1) * openingTotalSizeProbability p.1 (j+1)) *
          (ENNReal.ofReal (Fcrit p.2) * openingTotalSizeProbability p.2 (N-j+1)) := by ac_rfl
      _ = (w j * treeCoefficient j p.1) * (w (N-j) * treeCoefficient (N-j) p.2) := by
        rw [opening_mass_times_total_size_probability _ ha,
          opening_mass_times_total_size_probability _ hb]
      _ = (w j * w (N-j)) * (treeCoefficient j p.1 * treeCoefficient (N-j) p.2) := by ac_rfl
      _ = _ := by rw [show w j * w (N-j) = w N by simp only [w, ← pow_add, Nat.add_sub_of_le hle]]
  have hs : 0 < p.1+p.2 ∧ p.1+p.2 < Real.pi := ⟨add_pos h.1 h.2.1,h.2.2⟩
  rw [openingHeadDensity_apply, ite_eq_left hs, sourceOpeningFirstDensity, ite_eq_left h,
    opening_mass_times_total_size_probability 0 h0, hConv,
    ENNReal.mul_inv (Or.inl hw₀) (Or.inl hw₁)]
  symm
  calc
    _ = (w N)⁻¹ * w N * ((treeCoefficient N 0)⁻¹ *
        ∑ j ∈ Finset.range (N+1), treeCoefficient j p.1 * treeCoefficient (N-j) p.2) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hw₀ hw₁, one_mul]

private theorem opening_first_density_ae (N : ℕ) :
    openingHeadDensity N =ᵐ[(volume : Measure Pair)] sourceOpeningFirstDensity N := by
  have hx : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have ha : ∀ᵐ p : Pair ∂volume, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae hx
  have hb : ∀ᵐ p : Pair ∂volume, p.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae hx
  filter_upwards [ha,hb] with p ha hb
  by_cases h : 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < Real.pi
  · exact opening_first_density_inside N p h
  rw [sourceOpeningFirstDensity, ite_eq_right h, openingHeadDensity_apply]
  split_ifs with hs
  swap
  · rfl
  have hneg : p.1 < 0 ∨ p.2 < 0 := by
    by_contra! hp
    exact h ⟨lt_of_le_of_ne hp.1 (Ne.symm ha),lt_of_le_of_ne hp.2 (Ne.symm hb),hs.2⟩
  rcases hneg with h₁ | h₂
  · simp [opening_treeCoefficient_of_negative _ h₁]
  · simp [opening_treeCoefficient_of_negative _ h₂]

/-- The BMZ first pair, read from the original BC opposite-corner array. -/
def openingOutgoingHeadFromCorners (t : FiniteTree) : Pair :=
  openingHeadAngles (openingCornerTree t)

/-- The first outgoing angle pair of the actual labeled WP sample has the
original conditional branching mixture, with precisely both child counts.
Applying the inverse of the same corner transformation gives this readout
from the BC coordinates on the same sample. -/
theorem original_wp_opening_first_vertex_law (D : ClassicalFiniteWPDictionary B N hs W F)
    (hN : 2 ≤ N) :
    (wpProbability G 0 (N+2)).map
      (fun X => openingOutgoingHeadFromCorners (openingCornerTree (D.encode X).1)) =
      (volume : Measure Pair).withDensity (sourceOpeningFirstDensity N) := by
  have hm : Measurable (fun X => (D.encode X).1) := measurable_fst.comp D.measurable_encode
  simp only [openingOutgoingHeadFromCorners, openingCornerTree_twice]
  change (wpProbability G 0 (N+2)).map (openingHeadAngles ∘ fun X => (D.encode X).1) = _
  rw [← Measure.map_map openingHeadAngles_measurable hm, D.normalized_tree_law,
    original_opening_head_angle_law N hN, withDensity_congr_ae (opening_first_density_ae N)]

open WP.V5.Local.BorderedSource

/-- The positive degree-one reconstruction and BC angle array are read
jointly from the same original surface. The positive argument is the
original BMZ decoder with both prescribed zero-dimensional boundary factors. -/
theorem original_wp_opened_bmz_corner_joint_measure
    (D : ClassicalFiniteWPDictionary B N hs W F) {S : ClassicalBorderedTypeSource W}
    {L : ℝ} {hL : 0 < L} (BMZ : ClassicalPositiveBMZChart S hL) :
    (G.wpMeasure 0 (N+2) (fun _ => 0)).map
      (fun X => (openActualWPCusp D BMZ.decode X, openingCornerTree (D.encode X).1)) =
      ((2 : ℝ≥0∞) ^ (N+2-3)) •
        ((openingCornerCellSum N).prod Measure.count).map
          (fun x : FiniteTree × Equiv.Perm (Fin N) =>
            (BMZ.decode (openingCodeInsertion N (openingCornerTree x.1, x.2)), x.1)) := by
  let angles (X : G.Moduli 0 (N+2) (fun _ => 0)) :=
    (openingCornerTree (D.encode X).1, (D.encode X).2)
  let realize (x : FiniteTree × Equiv.Perm (Fin N)) :=
    (BMZ.decode (openingCodeInsertion N (openingCornerTree x.1, x.2)), x.1)
  have hAngles : Measurable angles :=
    (openingCornerTree_measurable.comp (measurable_fst.comp D.measurable_encode)).prodMk
      (measurable_snd.comp D.measurable_encode)
  have hRealize : Measurable realize :=
    (BMZ.measurable_decode.comp ((opening_code_insertion_measurable N).comp
      ((openingCornerTree_measurable.comp measurable_fst).prodMk measurable_snd))).prodMk
      measurable_fst
  have hEq : (fun X => (openActualWPCusp D BMZ.decode X, openingCornerTree (D.encode X).1)) =
      realize ∘ angles := by
    funext X
    simp only [realize, angles, Function.comp_apply, openingCornerTree_twice, openActualWPCusp]
  rw [hEq, ← Measure.map_map hRealize hAngles, show (G.wpMeasure 0 (N+2) (fun _ => 0)).map angles = _
    from original_wp_bmz_bc_labelled_corner_law D, Measure.map_smul _ hRealize.aemeasurable]

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.CoreMarking
open WP.V5.DenseGeometry
open WP.V5.Brownian.BC BorderedWP
open scoped UpperHalfPlane MatrixGroups

/-- The almost-everywhere BC corner array is the array of the same actual
inner atlas retained by the positive degree-one reconstruction. -/
theorem original_wp_opened_bmz_corners_on_actual_tiles_ae
    (D : ClassicalFiniteWPDictionary B N hs W F) {S : ClassicalBorderedTypeSource W}
    {L : ℝ} {hL : 0 < L} (BMZ : ClassicalPositiveBMZChart S hL) :
    ∀ᵐ X ∂wpProbability G 0 (N+2),
      ∃ t : StrictFiniteTree 0, t.val = (D.encode X).1 ∧
        RawAdmissible t.val.1 0 (rawCoordinates t.val.1 t.val.2) ∧
        let atlas := (F.realize t).geometry.atlas
        let Γ := openingFoldSurfaceGroup atlas (openingStrength L) (openingStrength_pos hL).le
        ∃ (η : MarkedRepresentation W.referencePeripheral (oneBoundaryLengths (N+2) L))
          (q : PSL2) (Apos : Vertex (.inl t.val) → PSL2),
          (Deck (B.group 0 (N+2) hs X)).map (MulAut.conj q).toMonoidHom = holonomyGroup atlas ∧
          S.toOriginal (oneBoundaryLengths (N+2) L) (oneBoundaryLengths_nonneg _ _ hL.le)
            (toModuli η) = openActualWPCusp D BMZ.decode X ∧
          (markedImage η).val.group = Γ.val.group.map (MulAut.conj (Apos (rootVertex _))).toMonoidHom ∧
          ∀ v, Apos v = Apos (rootVertex _) * atlas.chart v := by
  filter_upwards [actual_bmz_chart_original_inner_tiles_ae F D BMZ] with X hX
  obtain ⟨t, ht, q, Apos, eta, hOld, _hRoot, hEta, hNew, hAtlas, _⟩ := hX
  exact ⟨t, ht, (rawAdmissible_iff_strict t.val.1 0 t.val.2).mpr t.property,
    eta, q, Apos, hOld, hEta, hNew, hAtlas⟩

end WP.V5.CuspOpening
