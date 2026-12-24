import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningLeafHeightWPLaw
import Papers.WP.Proof.Geometry.CuspOpeningLeafAngle

/-! The lower-arc height in the normalized leaf quadrilateral is a real
geometric observable of the actual first-angle pair. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Classical
universe u v w

namespace WP.V5.Brownian.BC.OpeningHead
open WP.V5.CuspOpening

/-- Literal maximum of the normalized lower arcs constructed from the
original first angular pair. The null degenerate alternatives retain the
same harmless default as the envelope. -/
def normalizedOpeningTileHeight (p : Pair) : ℝ :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1+p.2 ∧ p.1+p.2 < Real.pi then
    normalizedLeafHeight (Real.tan ((Real.pi-(p.1+p.2))/2)/2)
  else 1

theorem normalizedOpeningTileHeight_measurable : Measurable normalizedOpeningTileHeight := by
  unfold normalizedOpeningTileHeight
  have hD : MeasurableSet {p : Pair | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1+p.2 ∧ p.1+p.2 < Real.pi} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
          (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)))
  apply Measurable.ite hD _ measurable_const
  apply normalizedLeafHeight_measurable.comp
  simp only [Real.tan_eq_sin_div_cos]
  fun_prop

theorem normalizedOpeningTileHeight_le_envelope (p : Pair) :
    normalizedOpeningTileHeight p ≤ openingLeafHeight p := by
  unfold normalizedOpeningTileHeight openingLeafHeight
  split_ifs
  · exact (normalized_leaf_height_le_envelope _).trans_eq (max_comm _ _)
  · exact le_rfl

/-- On an admissible angular pair this is the exact maximum on the two
physical semicircular arcs, whose previously constructed tangent ray
makes precisely the required exit angle with the vertical tangent. -/
theorem normalized_opening_tile_height_geometry (p : Pair)
    (hp : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1+p.2 ∧ p.1+p.2 < Real.pi) :
    let φ := Real.pi-(p.1+p.2)
    let h := Real.tan (φ/2)/2
    normalizedLeafAngle h = φ ∧
      IsGreatest (Complex.im '' (lowerLeafArc h ∪ lowerLeafArcRight h)) (normalizedOpeningTileHeight p) := by
  let φ := Real.pi-(p.1+p.2)
  let h := Real.tan (φ/2)/2
  have hφ : 0 < φ := sub_pos.mpr hp.2.2.2
  have hφπ : φ < Real.pi := sub_lt_self _ hp.2.2.1
  have hφh : φ/2 < Real.pi/2 := by linarith
  have hφ₀ : 0 ≤ φ/2 := by positivity
  have ht : 0 ≤ Real.tan (φ/2) := hφ₀.trans (Real.le_tan hφ₀ hφh)
  have hh : 0 ≤ h := by dsimp [h]; positivity
  change normalizedLeafAngle h = φ ∧ _
  constructor
  · rw [normalized_leaf_angle_eq h hh]
    have he : 2*h = Real.tan (φ/2) := by dsimp only [h]; ring
    rw [he,Real.arctan_tan (by linarith [Real.pi_pos]) hφh]
    ring
  · rw [normalizedOpeningTileHeight,ite_eq_left hp]
    exact normalized_leaf_height_isGreatest hh

open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.External.HyperbolicPacking

variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}
  {B : SourceBundle A hcomplete} {N : ℕ} {hs : WP.Stable 0 (N+2)}
  {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}

/-- The literal normalized lower-arc height of the first leaf tile
reconstructed from the original WP finite chart. -/
def originalWPNormalizedTileHeight (D : ClassicalFiniteWPDictionary B N hs W F)
    (X : G.Moduli 0 (N+2) (fun _ => 0)) : ℝ :=
  normalizedOpeningTileHeight (openingHeadAngles (D.encode X).1)

theorem originalWPNormalizedTileHeight_measurable (D : ClassicalFiniteWPDictionary B N hs W F) :
    Measurable (originalWPNormalizedTileHeight D) :=
  normalizedOpeningTileHeight_measurable.comp (openingHeadAngles_measurable.comp
    (measurable_fst.comp D.measurable_encode))

/-- Physical height has the original uniform inverse-square tail on
the same normalized WP law. The event is the actual maximum in the
normalized coordinate tile and is measurable. -/
theorem original_wp_normalized_tile_height_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (B : SourceBundle A hcomplete)
      (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
      (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F),
      ∀ t : ℝ, 2 ≤ t →
        WP.External.wpProbability G 0 (N+2) {X | t < originalWPNormalizedTileHeight D X} ≤
          ENNReal.ofReal (C/t^2) := by
  obtain ⟨C,hC,h⟩ := original_wp_opening_leaf_height_tail (A:=A)
  refine ⟨C,hC,?_⟩
  intro N hN B hs W F D t ht
  apply le_trans (measure_mono ?_) (h N hN B hs W F D t ht)
  intro X hX
  exact hX.trans_le (normalizedOpeningTileHeight_le_envelope (openingHeadAngles (D.encode X).1))

/-- The single-edge old code is the triply punctured limiting tile.
Its absent first pair has the fixed normalized height value used by
the original screen. -/
theorem original_wp_normalized_tile_height_triply_punctured_ae
    (hs : WP.Stable 0 (1+2)) (W : ClassicalWPTypeSource B 0 (1+2) hs)
    (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B 1 hs W F) :
    ∀ᵐ X ∂WP.External.wpProbability G 0 (1+2), originalWPNormalizedTileHeight D X = 1 := by
  change ∀ᵐ X ∂((G.wpMeasure 0 (1+2) (fun _ => 0) univ)⁻¹ •
    G.wpMeasure 0 (1+2) (fun _ => 0)), _
  apply Measure.ae_smul_measure
  filter_upwards [D.geometry_ae] with X hX
  have hN : (D.encode X).1.1.numLeaves = 1 := by
    obtain ⟨_,hN,_⟩ := hX
    exact hN
  clear hX
  unfold originalWPNormalizedTileHeight
  generalize ht : (D.encode X).1 = t at hN ⊢
  obtain ⟨s,v⟩ := t
  cases s with
  | nil => simp [openingHeadAngles,normalizedOpeningTileHeight]
  | node u a b =>
    simp only [BinaryTree.numLeaves] at hN
    have ha := BinaryTree.numLeaves_eq_numNodes_succ a
    have hb := BinaryTree.numLeaves_eq_numNodes_succ b
    omega

/-- Uniform (O.1) height tail for every stable planar leaf count, including
the exceptional triply punctured sphere. -/
theorem original_wp_normalized_tile_height_tail_all :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (B : SourceBundle A hcomplete)
      (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
      (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F),
      ∀ t : ℝ, 2 ≤ t →
        WP.External.wpProbability G 0 (N+2) {X | t < originalWPNormalizedTileHeight D X} ≤
          ENNReal.ofReal (C/t^2) := by
  obtain ⟨C,hC,hTall⟩ := original_wp_normalized_tile_height_tail (A:=A)
  refine ⟨C,hC,?_⟩
  intro N hN B hs W F D t ht
  by_cases hTwo : 2 ≤ N
  · exact hTall N hTwo B hs W F D t ht
  · have he : N = 1 := by omega
    subst N
    have hZero : WP.External.wpProbability G 0 (1+2)
        {X | t < originalWPNormalizedTileHeight D X} = 0 := by
      rw [show {X | t < originalWPNormalizedTileHeight D X} =
          {X | ¬¬ t < originalWPNormalizedTileHeight D X} by ext X; simp]
      rw [← ae_iff]
      filter_upwards [original_wp_normalized_tile_height_triply_punctured_ae hs W F D] with X hX
      rw [hX]
      linarith
    rw [hZero]
    exact bot_le

end WP.V5.Brownian.BC.OpeningHead
