import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftPatch

/-! In a retained cubic tree every uncut edge has an obtuse angle on
at least one end. Recursing away from the unique possible free cubic
vertex confines all other angle coordinates to one obtuse sector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot ComponentPruning CyclicReroot
open WP.V5.Brownian.BC.Geometry

private def angleTriangle (L : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < L}

private theorem measurableSet_angleTriangle (L : ℝ) : MeasurableSet (angleTriangle L) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))

private theorem planar_angle_triangle_volume_le (L : ℝ) (hL : 0 ≤ L) :
    (volume : Measure (ℝ × ℝ)) (angleTriangle L) ≤ ENNReal.ofReal (L ^ 2 / 2) := by
  let μ : Measure (ℝ × ℝ) := volume
  let S := Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L
  let T := angleTriangle L
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (L,L) - p
  let U := f ⁻¹' T
  have hm : MeasurePreserving f μ μ := Measure.measurePreserving_sub_left μ (L,L)
  have hT : MeasurableSet T := measurableSet_angleTriangle L
  have hU : MeasurableSet U := hT.preimage hm.measurable
  have hTU : Disjoint T U := Set.disjoint_left.mpr (by
    intro p hp hq
    change 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < L at hp
    change 0 < L-p.1 ∧ 0 < L-p.2 ∧ (L-p.1)+(L-p.2) < L at hq
    linarith [hp.2.2,hq.2.2])
  have hSub : T ∪ U ⊆ S := by
    intro p hp
    change p.1 ∈ Icc (0 : ℝ) L ∧ p.2 ∈ Icc (0 : ℝ) L
    rcases hp with hp | hp
    · change 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < L at hp
      exact ⟨⟨hp.1.le, by linarith [hp.2.1,hp.2.2]⟩,
        ⟨hp.2.1.le, by linarith [hp.1,hp.2.2]⟩⟩
    · change 0 < L-p.1 ∧ 0 < L-p.2 ∧ (L-p.1)+(L-p.2) < L at hp
      exact ⟨⟨by linarith [hp.2.1,hp.2.2], by linarith [hp.1]⟩,
        ⟨by linarith [hp.1,hp.2.2], by linarith [hp.2.1]⟩⟩
  have hSquare : μ S = ENNReal.ofReal (L^2) := by
    rw [show μ = volume from rfl, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hL, pow_two]
  have hRefl : μ U = μ T := by
    change μ (f ⁻¹' T) = _
    rw [← Measure.map_apply hm.measurable hT,hm.map_eq]
  have hAdd : μ T + μ T ≤ ENNReal.ofReal (L^2) := by
    calc
      _ = μ (T ∪ U) := by rw [measure_union hTU hU, hRefl]
      _ ≤ μ S := measure_mono hSub
      _ = _ := hSquare
  have hFin : μ T ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_right le_rfl |>.trans hAdd)
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAdd
  rw [ENNReal.toReal_add hFin hFin, ENNReal.toReal_ofReal (sq_nonneg _)] at hReal
  change μ T ≤ ENNReal.ofReal _
  rw [← ENNReal.ofReal_toReal hFin]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private def incomingObtuseAngles : Set (ℝ × ℝ) := angleTriangle (Real.pi / 2)

private def leftObtuseAngles : Set (ℝ × ℝ) :=
  positiveAngleTriangle ∩ {p | Real.pi / 2 < p.1}

private def rightObtuseAngles : Set (ℝ × ℝ) :=
  positiveAngleTriangle ∩ {p | Real.pi / 2 < p.2}

/-- Area bound for each of the three obtuse-angle sectors. -/
def obtuseAngleArea : ℝ≥0∞ := ENNReal.ofReal (Real.pi ^ 2 / 8)

private theorem obtuse_incoming_volume_le :
    (volume : Measure (ℝ × ℝ)) incomingObtuseAngles ≤ obtuseAngleArea := by
  unfold incomingObtuseAngles obtuseAngleArea
  simpa only [show (Real.pi / 2) ^ 2 / 2 = Real.pi ^ 2 / 8 by ring] using
    planar_angle_triangle_volume_le (Real.pi / 2) (by positivity)

private theorem obtuse_left_volume_le :
    (volume : Measure (ℝ × ℝ)) leftObtuseAngles ≤ obtuseAngleArea := by
  let L := Real.pi / 2
  let shift : ℝ × ℝ := (-L, 0)
  have hSub : leftObtuseAngles ⊆ (fun p => shift+p) ⁻¹' incomingObtuseAngles := by
    rintro p ⟨⟨hp,hq,hs⟩,ha⟩
    change Real.pi / 2 < p.1 at ha
    change 0 < -L+p.1 ∧ 0 < 0+p.2 ∧ (-L+p.1)+(0+p.2) < L
    dsimp only [L]
    exact ⟨by linarith, by linarith, by linarith⟩
  calc
    _ ≤ (volume : Measure (ℝ × ℝ)) ((fun p => shift+p) ⁻¹' incomingObtuseAngles) := measure_mono hSub
    _ = (volume : Measure (ℝ × ℝ)) incomingObtuseAngles :=
      measure_preimage_add _ _ _
    _ ≤ _ := obtuse_incoming_volume_le

private theorem obtuse_right_volume_le :
    (volume : Measure (ℝ × ℝ)) rightObtuseAngles ≤ obtuseAngleArea := by
  let L := Real.pi / 2
  let shift : ℝ × ℝ := (0, -L)
  have hSub : rightObtuseAngles ⊆ (fun p => shift+p) ⁻¹' incomingObtuseAngles := by
    rintro p ⟨⟨hp,hq,hs⟩,ha⟩
    change Real.pi / 2 < p.2 at ha
    change 0 < 0+p.1 ∧ 0 < -L+p.2 ∧ (0+p.1)+(-L+p.2) < L
    dsimp only [L]
    exact ⟨by linarith, by linarith, by linarith⟩
  calc
    _ ≤ (volume : Measure (ℝ × ℝ)) ((fun p => shift+p) ⁻¹' incomingObtuseAngles) := measure_mono hSub
    _ = (volume : Measure (ℝ × ℝ)) incomingObtuseAngles :=
      measure_preimage_add _ _ _
    _ ≤ _ := obtuse_incoming_volume_le

private def allCubicsPointUp : (s : Shape) → Set (Coordinates s)
  | .nil => univ
  | .node _ l r => (WP.V5.BC.splitBranch l r) ⁻¹'
      (incomingObtuseAngles ×ˢ (allCubicsPointUp l ×ˢ allCubicsPointUp r))

/-- Follow the only cubic edge that an obtuse angle at the root can point
along. Every other child points towards its parent. -/
private def uncutAngleEnvelope : (s : Shape) → Set (Coordinates s)
  | .nil => univ
  | .node _ l r => (WP.V5.BC.splitBranch l r) ⁻¹'
      ((positiveAngleTriangle ×ˢ (allCubicsPointUp l ×ˢ allCubicsPointUp r)) ∪
       ((leftObtuseAngles ×ˢ (uncutAngleEnvelope l ×ˢ allCubicsPointUp r)) ∪
        (rightObtuseAngles ×ˢ (allCubicsPointUp l ×ˢ uncutAngleEnvelope r))))

private theorem nil_graft_restore (s : Shape) (x : Coordinates s)
    (red : Option (LeafNodeIndex s)) :
    restore (fillPatchLeaves s x red (fun _ => .nil)) = decode s x ∧
      cutCubicMass (fillPatchLeaves s x red (fun _ => .nil)) = 0 := by
  induction s with
  | nil => cases red <;> exact ⟨rfl,rfl⟩
  | node u l r hL hR =>
    cases u
    rw [fillPatchLeaves]
    constructor
    · exact congrArg₂ (BinaryTree.node (firstAngles l r x)) (hL _ _).1 (hR _ _).1
    · change _ + _ = 0
      exact add_eq_zero.mpr ⟨(hL _ _).2, (hR _ _).2⟩

private theorem black_patch_no_cubic_cut (s : Shape) (x : Coordinates s)
    (red : Option (LeafNodeIndex s)) (hx : BlobPatchCell ⟨s,red.map Sum.inr⟩ x) :
    cutCubicMass (crop (decode s x)) = 0 := by
  have hc := original_black_cell_graft_crop s x red (fun _ => .nil) hx (fun _ _ => ⟨trivial,trivial⟩)
  have hn := nil_graft_restore s x red
  rw [hn.1] at hc
  rw [hc]
  exact hn.2

open _root_.Classical in
private theorem no_cubic_cut_at_child (s : Shape) (x : Coordinates s) (a : ℝ)
    (h : cutCubicMass
      (if cutAt a (decode s x) then .blackLeaf (decode s x) else crop (decode s x)) = 0) :
    cutCubicMass (crop (decode s x)) = 0 ∧
      (a ≤ Real.pi / 2 → s = .nil ∨ ¬incomingNonobtuse (decode s x)) := by
  classical
  by_cases hcut : cutAt a (decode s x)
  · rw [ite_eq_left hcut] at h
    cases s with
    | nil => exact ⟨rfl, fun _ => Or.inl rfl⟩
    | node u l r =>
      change (decode (.node u l r) x).numNodes = 0 at h
      cases u
      change (decode l (leftCoordinates l r x)).numNodes +
        (decode r (rightCoordinates l r x)).numNodes + 1 = 0 at h
      omega
  · rw [ite_eq_right hcut] at h
    exact ⟨h, fun ha => Or.inr (fun hc => hcut ⟨ha,hc⟩)⟩

private theorem uncutAngleEnvelope_of_crop (s : Shape) (x : Coordinates s)
    (hpos : allPositive (decode s x)) (hz : cutCubicMass (crop (decode s x)) = 0) :
    x ∈ uncutAngleEnvelope s ∧
      (s = .nil ∨ ¬incomingNonobtuse (decode s x) → x ∈ allCubicsPointUp s) := by
  classical
  induction s with
  | nil => exact ⟨mem_univ _, fun _ => mem_univ _⟩
  | node u l r hL hR =>
    cases u
    let a := firstAngles l r x
    let xl := leftCoordinates l r x
    let xr := rightCoordinates l r x
    let tl := decode l xl
    let tr := decode r xr
    change a ∈ positiveAngleTriangle ∧ allPositive tl ∧ allPositive tr at hpos
    change cutCubicMass (if cutAt a.1 tl then .blackLeaf tl else crop tl) +
      cutCubicMass (if cutAt a.2 tr then .blackLeaf tr else crop tr) = 0 at hz
    obtain ⟨hLeftMass,hRightMass⟩ := add_eq_zero.mp hz
    obtain ⟨hl,hlp⟩ := no_cubic_cut_at_child l xl a.1 hLeftMass
    obtain ⟨hr,hrp⟩ := no_cubic_cut_at_child r xr a.2 hRightMass
    have hlAll := hL xl hpos.2.1 hl
    have hrAll := hR xr hpos.2.2 hr
    have ha := hpos.1
    change 0 < a.1 ∧ 0 < a.2 ∧ a.1+a.2 < Real.pi at ha
    constructor
    · rw [uncutAngleEnvelope,mem_preimage,WP.V5.BC.splitBranch_apply]
      by_cases hleft : Real.pi / 2 < a.1
      · have hrUp := hrAll.2 (hrp (by linarith [ha.2.2]))
        exact Or.inr (Or.inl ⟨⟨hpos.1, hleft⟩, hlAll.1, hrUp⟩)
      by_cases hright : Real.pi / 2 < a.2
      · exact Or.inr (Or.inr ⟨⟨hpos.1, hright⟩, hlAll.2 (hlp (le_of_not_gt hleft)), hrAll.1⟩)
      · exact Or.inl ⟨hpos.1, hlAll.2 (hlp (le_of_not_gt hleft)),
          hrAll.2 (hrp (le_of_not_gt hright))⟩
    · intro hUp
      have hu : ¬(Real.pi / 2 ≤ a.1 + a.2) := hUp.resolve_left (by simp)
      change WP.V5.BC.splitBranch l r x ∈ incomingObtuseAngles ×ˢ _
      rw [WP.V5.BC.splitBranch_apply]
      exact ⟨⟨ha.1,ha.2.1,lt_of_not_ge hu⟩,
        hlAll.2 (hlp (by linarith [ha.2.1,lt_of_not_ge hu])),
        hrAll.2 (hrp (by linarith [ha.1,lt_of_not_ge hu]))⟩

private theorem blackPatchCell_subset_uncutAngleEnvelope (p : PatchShape) (hroot : ¬RootPortRed p) :
    {x | BlobPatchCell p x} ⊆ uncutAngleEnvelope p.shape := by
  rcases p with ⟨s,r⟩
  have hRed : ∃ red : Option (LeafNodeIndex s), r = red.map Sum.inr := by
    cases r with
    | none => exact ⟨none,rfl⟩
    | some i =>
      rcases i with u | i
      · cases u
        exact (hroot rfl).elim
      · exact ⟨some i,rfl⟩
  obtain ⟨red,rfl⟩ := hRed
  intro x hx
  exact (uncutAngleEnvelope_of_crop s x (strict_decode_allPositive s _ x hx.1)
    (black_patch_no_cubic_cut s x red hx)).1

private theorem measurableSet_leftObtuseAngles : MeasurableSet leftObtuseAngles :=
  (measurableSet_angleTriangle Real.pi).inter (measurableSet_lt measurable_const measurable_fst)

private theorem measurableSet_rightObtuseAngles : MeasurableSet rightObtuseAngles :=
  (measurableSet_angleTriangle Real.pi).inter (measurableSet_lt measurable_const measurable_snd)

private theorem measurableSet_allCubicsPointUp (s : Shape) : MeasurableSet (allCubicsPointUp s) := by
  induction s with
  | nil => exact MeasurableSet.univ
  | node u l r hl hr =>
    cases u
    exact ((measurableSet_angleTriangle _).prod (hl.prod hr)).preimage
      (WP.V5.BC.splitBranch l r).measurable

private theorem measurableSet_uncutAngleEnvelope (s : Shape) : MeasurableSet (uncutAngleEnvelope s) := by
  induction s with
  | nil => exact MeasurableSet.univ
  | node u l r hl hr =>
    cases u
    let hlUp := measurableSet_allCubicsPointUp l
    let hrUp := measurableSet_allCubicsPointUp r
    exact (((measurableSet_angleTriangle _).prod (hlUp.prod hrUp)).union
      ((measurableSet_leftObtuseAngles.prod (hl.prod hrUp)).union
        (measurableSet_rightObtuseAngles.prod (hlUp.prod hr)))).preimage
      (WP.V5.BC.splitBranch l r).measurable

private theorem splitBranch_preimage_prod_measure (l r : Shape) (A : Set (ℝ × ℝ))
    (B : Set (Coordinates l)) (C : Set (Coordinates r)) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    angleVolume (.node () l r) (WP.V5.BC.splitBranch l r ⁻¹' (A ×ˢ (B ×ˢ C))) =
      volume A * (angleVolume l B * angleVolume r C) := by
  change WP.V5.BC.angleVolume (.node () l r) _ =
    volume A * (WP.V5.BC.angleVolume l B * WP.V5.BC.angleVolume r C)
  rw [← Measure.map_apply (WP.V5.BC.splitBranch l r).measurable (hA.prod (hB.prod hC)),
    (WP.V5.BC.measurePreserving_splitBranch l r).map_eq,Measure.prod_prod,Measure.prod_prod]

private theorem angleVolume_nil_univ : angleVolume (.nil : Shape) univ = 1 := by
  change (Measure.pi (fun _ : Fin 0 => (volume : Measure (ℝ × ℝ)))) univ = 1
  rw [Measure.pi_univ]
  simp

private theorem allCubicsPointUp_volume_le (s : Shape) :
    angleVolume s (allCubicsPointUp s) ≤ obtuseAngleArea ^ s.numNodes := by
  induction s with
  | nil => simpa only [allCubicsPointUp,BinaryTree.numNodes,pow_zero] using angleVolume_nil_univ.le
  | node u l r hl hr =>
    cases u
    rw [allCubicsPointUp, splitBranch_preimage_prod_measure l r incomingObtuseAngles _ _
      (measurableSet_angleTriangle _) (measurableSet_allCubicsPointUp _) (measurableSet_allCubicsPointUp _)]
    calc
      _ ≤ obtuseAngleArea * (obtuseAngleArea ^ l.numNodes * obtuseAngleArea ^ r.numNodes) := by
        gcongr
        exact obtuse_incoming_volume_le
      _ = _ := by simp only [BinaryTree.numNodes,pow_add,pow_one]; ac_rfl

private theorem positiveAngleTriangle_volume_le :
    (volume : Measure (ℝ × ℝ)) positiveAngleTriangle ≤ 4 * obtuseAngleArea := by
  have h := planar_angle_triangle_volume_le Real.pi Real.pi_pos.le
  have he : ENNReal.ofReal (Real.pi ^ 2 / 2) = (4 : ℝ≥0∞) * obtuseAngleArea := by
    rw [obtuseAngleArea,show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  exact h.trans_eq he

private theorem uncutAngleEnvelope_volume_le (s : Shape) :
    angleVolume s (uncutAngleEnvelope s) ≤
      (6 * (s.numNodes : ℝ≥0∞) + 1) * obtuseAngleArea ^ s.numNodes := by
  induction s with
  | nil =>
    simpa only [uncutAngleEnvelope,BinaryTree.numNodes,Nat.cast_zero,mul_zero,zero_add,pow_zero,mul_one]
      using angleVolume_nil_univ.le
  | node u l r hl hr =>
    cases u
    let A := obtuseAngleArea
    let μ := angleVolume (.node () l r)
    let e := WP.V5.BC.splitBranch l r
    let T := positiveAngleTriangle ×ˢ (allCubicsPointUp l ×ˢ allCubicsPointUp r)
    let L := leftObtuseAngles ×ˢ (uncutAngleEnvelope l ×ˢ allCubicsPointUp r)
    let R := rightObtuseAngles ×ˢ (allCubicsPointUp l ×ˢ uncutAngleEnvelope r)
    have hT : μ (e ⁻¹' T) ≤ 4 * A * (A ^ l.numNodes * A ^ r.numNodes) := by
      rw [show μ (e ⁻¹' T) = _ from splitBranch_preimage_prod_measure l r _ _ _
        (measurableSet_angleTriangle _) (measurableSet_allCubicsPointUp _) (measurableSet_allCubicsPointUp _)]
      gcongr
      · exact positiveAngleTriangle_volume_le
      · exact allCubicsPointUp_volume_le l
      · exact allCubicsPointUp_volume_le r
    have hL : μ (e ⁻¹' L) ≤ A * (((6 * (l.numNodes : ℝ≥0∞) + 1) * A ^ l.numNodes) * A ^ r.numNodes) := by
      rw [show μ (e ⁻¹' L) = _ from splitBranch_preimage_prod_measure l r _ _ _
        measurableSet_leftObtuseAngles (measurableSet_uncutAngleEnvelope _) (measurableSet_allCubicsPointUp _)]
      gcongr
      · exact obtuse_left_volume_le
      · exact allCubicsPointUp_volume_le r
    have hR : μ (e ⁻¹' R) ≤ A * (A ^ l.numNodes * ((6 * (r.numNodes : ℝ≥0∞) + 1) * A ^ r.numNodes)) := by
      rw [show μ (e ⁻¹' R) = _ from splitBranch_preimage_prod_measure l r _ _ _
        measurableSet_rightObtuseAngles (measurableSet_allCubicsPointUp _) (measurableSet_uncutAngleEnvelope _)]
      gcongr
      · exact obtuse_right_volume_le
      · exact allCubicsPointUp_volume_le l
    change μ (e ⁻¹' (T ∪ (L ∪ R))) ≤ _
    rw [preimage_union,preimage_union]
    refine (measure_union_le _ _).trans ((add_le_add le_rfl (measure_union_le _ _)).trans ?_)
    refine (add_le_add hT (add_le_add hL hR)).trans ?_
    change _ ≤ (6 * ((l.numNodes + r.numNodes + 1 : ℕ) : ℝ≥0∞) + 1) *
      A ^ (l.numNodes + r.numNodes + 1)
    calc
      _ = (6 * ((l.numNodes + r.numNodes + 1 : ℕ) : ℝ≥0∞)) *
          A ^ (l.numNodes + r.numNodes + 1) := by
        simp only [Nat.cast_add,Nat.cast_one,pow_add,pow_one]
        ring
      _ ≤ _ := by gcongr; exact le_add_right le_rfl

/-- An original black-root angular cell with n cubic vertices has at most
one freely placed cubic coordinate in the ordinary angle triangle. -/
theorem blackPatch_angular_volume_bound (p : PatchShape) (hroot : ¬RootPortRed p) :
    patchAngularVolume p ≤ (6 * (p.shape.numNodes : ℝ≥0∞) + 1) *
      (ENNReal.ofReal (Real.pi ^ 2 / 8)) ^ p.shape.numNodes := by
  rw [patchAngularVolume,patchCellMeasure,Measure.restrict_apply_univ]
  exact (measure_mono (blackPatchCell_subset_uncutAngleEnvelope p hroot)).trans
    (uncutAngleEnvelope_volume_le p.shape)

end WP.V5.Brownian.BC.OrdinaryOffspring
