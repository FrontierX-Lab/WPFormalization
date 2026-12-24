import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistComponent
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.LocalSideArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NearbyWaistCount

/-! A common full deck window for a one-waist crossing and the two
physical area certificates on its chosen sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set MeasureTheory Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.DeckPathBorel WP.V5.Local.WordGraphBorel WP.V5.Local.FullWordCut
open WP.V5.Local.ParabolicCut
open WP.V5.Local.WindowGroup WP.V5.Local.WindowSupport WP.V5.Local.Factorial WP.V5.Local.BallBorel
open WP.V5.Local.WindowLaw
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- The endpoints avoid the lifted waist. The straight Klein chord meets
the designated axis and all of its waist contacts are on that axis. -/
def singleWaistCrossing (Γ : SurfaceGroup) (a : PSL2) (x y : ℍ) : Prop :=
  x ∉ translatedAxis Γ a ∧ y ∉ translatedAxis Γ a ∧
    (∃ t : unitInterval, kleinSegment x y t ∈ axisSet a) ∧
    ∀ t : unitInterval, kleinSegment x y t ∈ translatedAxis Γ a →
      kleinSegment x y t ∈ axisSet a

private theorem sameAxisContact_iff_periodic_contact
    (Γ : SurfaceGroup) (a : PSL2) (x y : ℍ) (ha : IsAxial a)
    (hS : hasSimpleWaistTrace Γ a) :
    (∀ t : unitInterval, kleinSegment x y t ∈ translatedAxis Γ a →
      kleinSegment x y t ∈ axisSet a) ↔
    ∀ g ∈ Γ.val.group, (((Γ, a), (x, y)), g) ∈ actualDeckWaistChordContact →
      ∃ n : ℤ, g = a ^ n := by
  constructor
  · intro h g hg hG
    obtain ⟨t, ht⟩ := hG
    let z := kleinSegment x y t
    have hAll : z ∈ translatedAxis Γ a :=
      mem_iUnion.mpr ⟨⟨g, hg⟩, g⁻¹ • z, ht, smul_inv_smul _ _⟩
    have hAz : z ∈ axisSet (g * a * g⁻¹) := by
      rw [axisSet_conjugate]
      exact ⟨g⁻¹ • z, ht, smul_inv_smul _ _⟩
    exact hS g hg ⟨z, h t hAll, hAz⟩
  · intro h t ht
    let z := kleinSegment x y t
    obtain ⟨g, w, hw, hEq⟩ := mem_iUnion.mp ht
    have hG : (((Γ, a), (x, y)), g.val) ∈ actualDeckWaistChordContact := by
      refine ⟨t, ?_⟩
      change g.val⁻¹ • kleinSegment x y t ∈ axisSet a
      rw [← hEq, inv_smul_smul]
      exact hw
    obtain ⟨n, hn⟩ := h g g.property hG
    obtain ⟨f, hf, P, hP, hF⟩ := ha
    rw [axisSet_eq_range a f hf P hP hF] at hw ⊢
    obtain ⟨s, rfl⟩ := hw
    refine ⟨s + n * P, ?_⟩
    rw [← psl_zpow_smul_axis a f P hF]
    exact hn ▸ hEq

private theorem measurableSet_nearby_singleWaistCrossing (R d L : ℝ) (x y : ℍ) :
    MeasurableSet {q : SurfaceGroup × PSL2 |
      nearbySimpleWaist R d L q.1 q.2 ∧ singleWaistCrossing q.1 q.2 x y} := by
  let S := SurfaceGroup × PSL2
  let V : Set (S × PSL2) := {p | ((p.1, (x, y)), p.2) ∈ actualDeckWaistChordContact ∧
    ¬∃ n : ℤ, p.2 = p.1.2 ^ n}
  have hP : MeasurableSet {p : S × PSL2 | ∃ n : ℤ, p.2 = p.1.2 ^ n} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_eq_fun measurable_snd ((continuous_zpow n).measurable.comp measurable_fst.snd)
  have hV : MeasurableSet V :=
    (measurableSet_actualDeckWaistChordContact.preimage
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).inter hP.compl
  have hBad := measurableSet_exists_deck Prod.fst measurable_fst V hV
  have hX : MeasurableSet {p : S | x ∉ translatedAxis p.1 p.2} :=
    (measurableSet_translatedAxis.preimage (measurable_id.prodMk measurable_const)).compl
  have hY : MeasurableSet {p : S | y ∉ translatedAxis p.1 p.2} :=
    (measurableSet_translatedAxis.preimage (measurable_id.prodMk measurable_const)).compl
  have hHit : MeasurableSet {p : S | ∃ t : unitInterval, kleinSegment x y t ∈ axisSet p.2} := by
    have h := measurableSet_actualDeckWaistChordContact.preimage
      ((measurable_id.prodMk (measurable_const (a := (x, y)))).prodMk (measurable_const (a := (1 : PSL2))))
    convert h using 1
    ext p
    simp only [Set.mem_preimage, mem_actualDeckWaistChordContact, Set.mem_ofPred_eq, id_eq, inv_one, one_smul]
  have hEq : {p : S | nearbySimpleWaist R d L p.1 p.2 ∧ singleWaistCrossing p.1 p.2 x y} =
      {p : S | nearbySimpleWaist R d L p.1 p.2} ∩
        ({p : S | x ∉ translatedAxis p.1 p.2} ∩
          ({p : S | y ∉ translatedAxis p.1 p.2} ∩
            ({p : S | ∃ t : unitInterval, kleinSegment x y t ∈ axisSet p.2} ∩
              {p : S | ∃ g : PSL2, g ∈ p.1.val.group ∧ (p, g) ∈ V}ᶜ))) := by
    ext p
    simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, singleWaistCrossing, V]
    apply and_congr_right
    intro hp
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    rw [sameAxisContact_iff_periodic_contact p.1 p.2 x y hp.2.1 hp.2.2.1]
    push Not
    rfl
  rw [hEq]
  exact (measurableSet_nearbySimpleWaist R d L).inter
    (hX.inter (hY.inter (hHit.inter hBad.compl)))

/-- The finite-window event uses two points in a fixed countable lifted
set, the same nearby waist, and both exact local physical areas. -/
def hasTwoLargeLocalWaistSides (D : Set ℍ) (R d L m : ℝ) (M : ℝ≥0∞)
    (Γ : SurfaceGroup) : Prop :=
  ∃ a : PSL2, nearbySimpleWaist R d L Γ a ∧
    ∃ x ∈ D, ∃ y ∈ D,
      dist UpperHalfPlane.I x ≤ m ∧ dist UpperHalfPlane.I y ≤ m ∧
      singleWaistCrossing Γ a x y ∧
      M < localWaistSideArea Γ a x m ∧ M < localWaistSideArea Γ a y m

theorem measurableSet_hasTwoLargeLocalWaistSides (D : Set ℍ) (hD : D.Countable)
    (R d L m : ℝ) (M : ℝ≥0∞) :
    MeasurableSet {Γ : SurfaceGroup | hasTwoLargeLocalWaistSides D R d L m M Γ} := by
  let S := SurfaceGroup × PSL2
  let B (x y : ℍ) : Set S :=
    {p | nearbySimpleWaist R d L p.1 p.2 ∧
      dist UpperHalfPlane.I x ≤ m ∧ dist UpperHalfPlane.I y ≤ m ∧
      singleWaistCrossing p.1 p.2 x y ∧
      M < localWaistSideArea p.1 p.2 x m ∧ M < localWaistSideArea p.1 p.2 y m}
  have hB (x y : ℍ) : MeasurableSet (B x y) := by
    have hX := (measurable_localWaistSideArea m).comp
      (measurable_id.prodMk (measurable_const (a := x)))
    have hY := (measurable_localWaistSideArea m).comp
      (measurable_id.prodMk (measurable_const (a := y)))
    have h := (measurableSet_nearby_singleWaistCrossing R d L x y).inter
      ((measurableSet_lt (measurable_const (a := M)) hX).inter
        (measurableSet_lt (measurable_const (a := M)) hY))
    have hCond : MeasurableSet {p : S | dist UpperHalfPlane.I x ≤ m ∧ dist UpperHalfPlane.I y ≤ m} :=
      MeasurableSet.const _
    convert h.inter hCond using 1
    ext p
    change (nearbySimpleWaist R d L p.1 p.2 ∧ dist UpperHalfPlane.I x ≤ m ∧
      dist UpperHalfPlane.I y ≤ m ∧ singleWaistCrossing p.1 p.2 x y ∧
      M < localWaistSideArea p.1 p.2 x m ∧ M < localWaistSideArea p.1 p.2 y m) ↔
      ((nearbySimpleWaist R d L p.1 p.2 ∧ singleWaistCrossing p.1 p.2 x y) ∧
        (M < localWaistSideArea p.1 p.2 x m ∧ M < localWaistSideArea p.1 p.2 y m)) ∧
        (dist UpperHalfPlane.I x ≤ m ∧ dist UpperHalfPlane.I y ≤ m)
    tauto
  let : Countable D := hD.to_subtype
  let V : Set S := ⋃ x : D, ⋃ y : D, B x y
  have hV : MeasurableSet V := MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y => hB x y
  have h := measurableSet_exists_deck id measurable_id V hV
  convert h using 1
  ext Γ
  constructor
  · rintro ⟨a, ha, x, hx, y, hy, ht⟩
    exact ⟨a, ha.1.1, mem_iUnion.mpr ⟨⟨x, hx⟩, mem_iUnion.mpr ⟨⟨y, hy⟩, ha, ht⟩⟩⟩
  · rintro ⟨a, _, h⟩
    obtain ⟨x, hx⟩ := mem_iUnion.mp h
    obtain ⟨y, ha, ht⟩ := mem_iUnion.mp hx
    exact ⟨a, ha, x.val, x.property, y.val, y.property, ht⟩

theorem hasTwoLargeLocalWaistSides_iff_fullWindow (D : Set ℍ)
    (R d L m : ℝ) (M : ℝ≥0∞) (Γ : SurfaceGroup) (n : ℕ)
    (hL : 0 ≤ L) (hn : 2*(R+L) ≤ n) (hm : 2*m ≤ n) (hRm : R+m+L ≤ n) :
    hasTwoLargeLocalWaistSides D R d L m M Γ ↔
      hasTwoLargeLocalWaistSides D R d L m M (fullWindowSurface Γ n) := by
  let K := fullWindowSurface Γ n
  have hW := (fullWindowSurface_window_eq Γ n).symm
  have hA (a : PSL2) := nearbySimpleWaist_iff_fullWindow (R := R) (d := d) Γ n hL hn a
  have hRest (a : PSL2) (ha : nearbySimpleWaist R d L Γ a)
      (x y : ℍ) (hx : dist UpperHalfPlane.I x ≤ m) (hy : dist UpperHalfPlane.I y ≤ m) :
      (singleWaistCrossing Γ a x y ∧ M < localWaistSideArea Γ a x m ∧
        M < localWaistSideArea Γ a y m) ↔
        (singleWaistCrossing K a x y ∧ M < localWaistSideArea K a x m ∧
          M < localWaistSideArea K a y m) := by
    have hb := (hA a).mp ha
    obtain ⟨f, hf, P, hP, hF⟩ := ha.2.1
    obtain ⟨z, hz, hzA⟩ := ha.2.2.2.2
    have hzR : dist UpperHalfPlane.I z ≤ R := by simpa only [mem_closedBall, dist_comm] using hz
    have hLen := (pslWaistLength_eq_period a f hf P hP hF).symm.trans_le ha.2.2.2.1.2
    have hBound : R + m + P ≤ n := by linarith only [hLen, hRm]
    have hArea (w : ℍ) := localWaistSideArea_agrees_of_fullWindow n hW a ha.1.1 hb.1.1
      f hf P hP hF R m z w hzA hzR hBound hm
    have hAxis (w : ℍ) (hw : dist UpperHalfPlane.I w ≤ m) :=
      translatedAxis_agrees_of_fullWindow n hW a ha.1.1 hb.1.1 f hf P hP hF
        R m z w hzA hzR hw hBound
    dsimp only [K]
    rw [hArea x, hArea y, singleWaistCrossing, singleWaistCrossing, hAxis x hx, hAxis y hy]
    have hChord (t : unitInterval) := hAxis _ (kleinSegment_in_rootBall m x y hx hy t)
    simp only [hChord]
  constructor
  · rintro ⟨a, ha, x, hx, y, hy, hx', hy', hrest⟩
    exact ⟨a, (hA a).mp ha, x, hx, y, hy, hx', hy', (hRest a ha x y hx' hy').mp hrest⟩
  · rintro ⟨a, ha, x, hx, y, hy, hx', hy', hrest⟩
    have hb := (hA a).mpr ha
    exact ⟨a, hb, x, hx, y, hy, hx', hy', (hRest a hb x y hx' hy').mpr hrest⟩

/-- The same fixed-window path event is Borel on configurations. This is
the original full-window pushforward used in W.4 of the same WP law. -/
theorem hasTwoLargeLocalWaistSides_has_Borel_window (D : Set ℍ) (hD : D.Countable)
    (R d L m : ℝ) (M : ℝ≥0∞) (n : ℕ) (hL : 0 ≤ L)
    (hn : 2*(R+L) ≤ n) (hm : 2*m ≤ n) (hRm : R+m+L ≤ n) :
    ∃ E : Set (Configuration PSL2), MeasurableSet E ∧
      ∀ Γ : SurfaceGroup, actualFullWindow Γ n ∈ E ↔
        hasTwoLargeLocalWaistSides D R d L m M Γ := by
  let := WP.V5.Local.BallBorel.ClassicalTopology.secondCountableSubgroupState
  let V : Set GoodConfiguration := {q | hasTwoLargeLocalWaistSides D R d L m M (generatedSurface q)}
  have hV : MeasurableSet V :=
    (measurableSet_hasTwoLargeLocalWaistSides D hD R d L m M).preimage measurable_generatedSurface
  refine ⟨Subtype.val '' V,
    (MeasurableEmbedding.subtype_coe measurableSet_goodConfiguration).measurableSet_image' hV, ?_⟩
  intro Γ
  let q : GoodConfiguration := ⟨actualFullWindow Γ n, actual_full_window_validGenerated Γ n⟩
  have he : q.val ∈ Subtype.val '' V ↔ q ∈ V := Subtype.val_injective.mem_set_image
  change q.val ∈ Subtype.val '' V ↔ _
  rw [he]
  exact (hasTwoLargeLocalWaistSides_iff_fullWindow D R d L m M Γ n hL hn hm hRm).symm

/-- On the actual framed W.4 law, the one-waist event with two local
physical areas has its original finite-window TV expectation limit. -/
theorem two_large_local_waist_sides_probability_tendsto
    (D : Set ℍ) (hD : D.Countable) (R d L m : ℝ) (M : ℝ≥0∞) (n : ℕ)
    (hL : 0 ≤ L) (hn : 2*(R+L) ≤ n) (hm : 2*m ≤ n) (hRm : R+m+L ≤ n)
    (μ : Measure SurfaceGroup) (ν : ℕ → Measure SurfaceGroup)
    [IsFiniteMeasure μ] [∀ k, IsFiniteMeasure (ν k)]
    (hTV : Tendsto (fun k => totalVariationDistance
        ((ν k).map (fun Γ => actualFullWindow Γ n))
        (μ.map (fun Γ => actualFullWindow Γ n))) atTop (𝓝 0)) :
    Tendsto (fun k => ((ν k) {Γ | hasTwoLargeLocalWaistSides D R d L m M Γ}).toReal)
      atTop (𝓝 ((μ {Γ | hasTwoLargeLocalWaistSides D R d L m M Γ}).toReal)) := by
  obtain ⟨E, hE, he⟩ := hasTwoLargeLocalWaistSides_has_Borel_window D hD R d L m M n hL hn hm hRm
  let Q (Γ : SurfaceGroup) := actualFullWindow Γ n
  let : IsFiniteMeasure (μ.map Q) := Measure.isFiniteMeasure_map μ Q
  let (k : ℕ) : IsFiniteMeasure ((ν k).map Q) := Measure.isFiniteMeasure_map (ν k) Q
  have hQ : Measurable Q := measurable_actual_full_window n
  have hEq (ρ : Measure SurfaceGroup) :
      (ρ.map Q) E = ρ {Γ | hasTwoLargeLocalWaistSides D R d L m M Γ} := by
    rw [Measure.map_apply hQ hE]
    congr 1
    exact Set.ext he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hTV ε hε] with k hk
  rw [Real.dist_eq, ← hEq, ← hEq]
  have hlt : totalVariationDistance ((ν k).map Q) (μ.map Q) < ε := by
    apply (le_abs_self _).trans_lt
    simpa only [Q, Real.dist_eq, sub_zero] using hk
  exact (WP.V5.Local.Factorial.TVProof.event_le_totalVariationDistance
    ((ν k).map Q) (μ.map Q) E hE).trans_lt hlt

theorem twoLargeLocalWaistSides_mono (D : Set ℍ) (R d L : ℝ) (M : ℝ≥0∞) :
    Monotone (fun m : ℝ => {Γ : SurfaceGroup | hasTwoLargeLocalWaistSides D R d L m M Γ}) := by
  intro m n h Γ hΓ
  obtain ⟨a, ha, x, hx, y, hy, hx', hy', hC, hX, hY⟩ := hΓ
  exact ⟨a, ha, x, hx, y, hy, hx'.trans h, hy'.trans h, hC,
    hX.trans_le (localWaistSideArea_mono Γ a x h), hY.trans_le (localWaistSideArea_mono Γ a y h)⟩

/-- The same prelimit eventual bound for every fixed local radius controls
the countable exhaustion under the limiting IRS. The local radius may
depend on the threshold, but is fixed before taking the sequence limit. -/
theorem twoLargeLocalWaistSides_union_measure_le
    (D : Set ℍ) (hD : D.Countable) (R d L : ℝ) (M : ℝ≥0∞) (hL : 0 ≤ L)
    (μ : Measure SurfaceGroup) (ν : ℕ → Measure SurfaceGroup)
    [IsFiniteMeasure μ] [∀ k, IsFiniteMeasure (ν k)]
    (hTV : ∀ n : ℕ, Tendsto (fun k => totalVariationDistance
        ((ν k).map (fun Γ => actualFullWindow Γ n))
        (μ.map (fun Γ => actualFullWindow Γ n))) atTop (𝓝 0))
    (ε : ℝ)
    (hBound : ∀ m : ℕ, ∀ᶠ k in atTop,
      ((ν k) {Γ | hasTwoLargeLocalWaistSides D R d L m M Γ}).toReal ≤ ε) :
    μ (⋃ m : ℕ, {Γ | hasTwoLargeLocalWaistSides D R d L m M Γ}) ≤ ENNReal.ofReal ε := by
  have hMono : Monotone (fun m : ℕ => {Γ : SurfaceGroup |
      hasTwoLargeLocalWaistSides D R d L m M Γ}) :=
    fun _ _ h => twoLargeLocalWaistSides_mono D R d L M (Nat.cast_le.mpr h)
  rw [hMono.measure_iUnion]
  apply iSup_le
  intro m
  obtain ⟨n, hn⟩ := exists_nat_ge (max (2*(R+L)) (max (2*(m : ℝ)) (R+m+L)))
  have hs := max_le_iff.mp hn
  have hT := two_large_local_waist_sides_probability_tendsto D hD R d L m M n hL hs.1
    (max_le_iff.mp hs.2).1 (max_le_iff.mp hs.2).2 μ ν (hTV n)
  have h := ENNReal.ofReal_le_ofReal (le_of_tendsto hT (hBound m))
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  exact h

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
