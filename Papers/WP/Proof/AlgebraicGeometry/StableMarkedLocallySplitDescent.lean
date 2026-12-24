import Papers.WP.Proof.AlgebraicGeometry.StableMarkedSplitDescent
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCartesianEffectiveDescent

/-! Cartesian transition maps for the original stable family along local sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} {g n : ℕ}
  (u : T ⟶ S) (F : StableMarkedCurveFamily T g n)
  (a : cartesianStableFamily F (pullback.fst u u) ≅ cartesianStableFamily F (pullback.snd u u))
  (𝒰 : S.OpenCover) (s : ∀ i, 𝒰.X i ⟶ T) (hs : ∀ i, s i ≫ u = 𝒰.f i)

private abbrev localFamily (i : 𝒰.I₀) := cartesianStableFamily F (s i)

private abbrev localProjection (i : 𝒰.I₀) :
    (localFamily F 𝒰 s i).prestable.curve ⟶ 𝒰.X i :=
  (localFamily F 𝒰 s i).prestable.projection

private abbrev localCurveToUpstairs (i : 𝒰.I₀) :
    (localFamily F 𝒰 s i).prestable.curve ⟶ F.prestable.curve :=
  pullback.fst F.prestable.projection (s i)

local notation "q" => localProjection F 𝒰 s
local notation "x" => localCurveToUpstairs F 𝒰 s
local notation "O" => chartOverlap 𝒰 q
local notation "l" => chartOverlapFst 𝒰 q
local notation "r" => chartOverlapSnd 𝒰 q
local notation "p" => F.prestable.projection
local notation "R" => pullback u u
local notation "f" => pullback.fst u u
local notation "b" => pullback.snd u u

private def localOverlapPair (i j : 𝒰.I₀) : O i j ⟶ R :=
  pullback.lift (l i j ≫ q i ≫ s i) (r i j ≫ s j) (by
    simpa only [Category.assoc, hs] using
      (show l i j ≫ q i ≫ 𝒰.f i = r i j ≫ 𝒰.f j from pullback.condition))

@[reassoc, simp]
private theorem localOverlapPair_fst (i j : 𝒰.I₀) :
    localOverlapPair u F 𝒰 s hs i j ≫ f = l i j ≫ q i ≫ s i :=
  pullback.lift_fst _ _ _

@[reassoc, simp]
private theorem localOverlapPair_snd (i j : 𝒰.I₀) :
    localOverlapPair u F 𝒰 s hs i j ≫ b = r i j ≫ s j :=
  pullback.lift_snd _ _ _

private theorem sourcePoint_over (i j : 𝒰.I₀) :
    (l i j ≫ x i) ≫ p = localOverlapPair u F 𝒰 s hs i j ≫ f := by
  rw [Category.assoc, localOverlapPair_fst]
  congr 1
  exact pullback.condition

private def transportedPoint (i j : 𝒰.I₀) : O i j ⟶ F.prestable.curve :=
  stableMarkedCechTransport u F a (localOverlapPair u F 𝒰 s hs i j) (l i j ≫ x i)
    (sourcePoint_over u F 𝒰 s hs i j)

@[reassoc]
private theorem transportedPoint_over (i j : 𝒰.I₀) :
    transportedPoint u F a 𝒰 s hs i j ≫ p = r i j ≫ s j := by
  rw [transportedPoint, stableMarkedCechTransport_over, localOverlapPair_snd]

private def transportedChart (i j : 𝒰.I₀) : O i j ⟶ (localFamily F 𝒰 s j).prestable.curve :=
  pullback.lift (transportedPoint u F a 𝒰 s hs i j) (r i j)
    (transportedPoint_over u F a 𝒰 s hs i j)

@[reassoc, simp]
private theorem transportedChart_over (i j : 𝒰.I₀) :
    transportedChart u F a 𝒰 s hs i j ≫ q j = r i j :=
  pullback.lift_snd _ _ _

@[reassoc, simp]
private theorem transportedChart_point (i j : 𝒰.I₀) :
    transportedChart u F a 𝒰 s hs i j ≫ x j = transportedPoint u F a 𝒰 s hs i j :=
  pullback.lift_fst _ _ _

private def locallySplitTransition (i j : 𝒰.I₀) : O i j ⟶ O j i :=
  pullback.lift (transportedChart u F a 𝒰 s hs i j) (l i j ≫ q i) (by
    rw [← Category.assoc, transportedChart_over]
    exact pullback.condition.symm)

@[reassoc, simp]
private theorem locallySplitTransition_fst (i j : 𝒰.I₀) :
    locallySplitTransition u F a 𝒰 s hs i j ≫ l j i = transportedChart u F a 𝒰 s hs i j :=
  pullback.lift_fst _ _ _

@[reassoc, simp]
private theorem locallySplitTransition_snd (i j : 𝒰.I₀) :
    locallySplitTransition u F a 𝒰 s hs i j ≫ r j i = l i j ≫ q i :=
  pullback.lift_snd _ _ _

/-- The scheme-chart transitions are induced by the given Čech maps
after pulling the actual stable family back along each local section. -/
def locallySplitCartesianTransitions (h : StableMarkedCechCocycle u F a) :
    CartesianOverlapTransitions 𝒰 q where
  map := locallySplitTransition u F a 𝒰 s hs
  left := locallySplitTransition_snd u F a 𝒰 s hs
  right i j := by rw [locallySplitTransition_fst_assoc, transportedChart_over]
  self i := by
    have hbase : l i i ≫ q i = r i i := by
      apply (cancel_mono (𝒰.f i)).mp
      simpa only [Category.assoc] using
        (show l i i ≫ q i ≫ 𝒰.f i = r i i ≫ 𝒰.f i from pullback.condition)
    have hdiag : localOverlapPair u F 𝒰 s hs i i ≫ f =
        localOverlapPair u F 𝒰 s hs i i ≫ b := by
      rw [localOverlapPair_fst, localOverlapPair_snd, ← Category.assoc, hbase]
    apply pullback.hom_ext
    · rw [locallySplitTransition_fst, Category.id_comp]
      apply pullback.hom_ext
      · rw [transportedChart_point, transportedPoint]
        exact stableMarkedCechTransport_diagonal u F a h _ hdiag _ _
      · change transportedChart u F a 𝒰 s hs i i ≫ q i = l i i ≫ q i
        rw [transportedChart_over, hbase]
    · rw [locallySplitTransition_snd, Category.id_comp, hbase]

private theorem stableMarkedCechTransport_on_mark {V : Scheme.{0}} (w : V ⟶ R)
    (k : Fin n) (hk : ((w ≫ f) ≫ F.prestable.marks k) ≫ p = w ≫ f) :
    stableMarkedCechTransport u F a w ((w ≫ f) ≫ F.prestable.marks k) hk =
      (w ≫ b) ≫ F.prestable.marks k := by
  let m₀ := cartesianMarks p f F.prestable.marks F.prestable.section_eq k
  let m₁ := cartesianMarks p b F.prestable.marks F.prestable.section_eq k
  have h₀ : m₀ ≫ pullback.fst p f = f ≫ F.prestable.marks k :=
    cartesianMarks_fst p f F.prestable.marks F.prestable.section_eq k
  have h₁ : m₁ ≫ pullback.fst p b = b ≫ F.prestable.marks k :=
    cartesianMarks_fst p b F.prestable.marks F.prestable.section_eq k
  have h₀' : m₀ ≫ pullback.snd p f = 𝟙 _ :=
    cartesianMarks_snd p f F.prestable.marks F.prestable.section_eq k
  have hL : pullback.lift ((w ≫ f) ≫ F.prestable.marks k) w hk = w ≫ m₀ := by
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, Category.assoc, h₀]
    · simp only [pullback.lift_snd, Category.assoc, h₀', Category.comp_id]
  have ha : m₀ ≫ a.hom.iso.hom = m₁ := a.hom.marks k
  unfold stableMarkedCechTransport
  rw [hL, Category.assoc, ← Category.assoc m₀, ha, h₁, Category.assoc]

/-- The local transition carries each original ordered mark to the same
ordered mark in the next chart. -/
theorem locallySplitCartesianTransitions_marks (h : StableMarkedCechCocycle u F a)
    (i j : 𝒰.I₀) (k : Fin n) :
    chartOverlapMark 𝒰 (localFamily F 𝒰 s) i j k ≫
      (locallySplitCartesianTransitions u F a 𝒰 s hs h).map i j =
    (pullbackSymmetry (𝒰.f i) (𝒰.f j)).hom ≫
      chartOverlapMark 𝒰 (localFamily F 𝒰 s) j i k := by
  let I := pullback (𝒰.f i) (𝒰.f j)
  let α : I ⟶ 𝒰.X i := pullback.fst _ _
  let β : I ⟶ 𝒰.X j := pullback.snd _ _
  let m := chartOverlapMark 𝒰 (localFamily F 𝒰 s) i j k
  let m' := chartOverlapMark 𝒰 (localFamily F 𝒰 s) j i k
  let sw := (pullbackSymmetry (𝒰.f i) (𝒰.f j)).hom
  let w := m ≫ localOverlapPair u F 𝒰 s hs i j
  have hmL : m ≫ l i j = α ≫ (localFamily F 𝒰 s i).prestable.marks k :=
    chartOverlapMark_fst 𝒰 (localFamily F 𝒰 s) i j k
  have hmR : m ≫ r i j = β := pullback.lift_snd _ _ _
  have hmL' : m' ≫ l j i = pullback.fst (𝒰.f j) (𝒰.f i) ≫
      (localFamily F 𝒰 s j).prestable.marks k :=
    chartOverlapMark_fst 𝒰 (localFamily F 𝒰 s) j i k
  have hmR' : m' ≫ r j i = pullback.snd (𝒰.f j) (𝒰.f i) := pullback.lift_snd _ _ _
  have hiX : (localFamily F 𝒰 s i).prestable.marks k ≫ x i = s i ≫ F.prestable.marks k :=
    cartesianMarks_fst p (s i) F.prestable.marks F.prestable.section_eq k
  have hjX : (localFamily F 𝒰 s j).prestable.marks k ≫ x j = s j ≫ F.prestable.marks k :=
    cartesianMarks_fst p (s j) F.prestable.marks F.prestable.section_eq k
  have hiQ : (localFamily F 𝒰 s i).prestable.marks k ≫ q i = 𝟙 _ :=
    (localFamily F 𝒰 s i).prestable.section_eq k
  have hjQ : (localFamily F 𝒰 s j).prestable.marks k ≫ q j = 𝟙 _ :=
    (localFamily F 𝒰 s j).prestable.section_eq k
  have hw₀ : w ≫ f = α ≫ s i := by
    change (m ≫ localOverlapPair u F 𝒰 s hs i j) ≫ f = _
    rw [Category.assoc, localOverlapPair_fst, ← Category.assoc m, hmL, Category.assoc,
      ← Category.assoc ((localFamily F 𝒰 s i).prestable.marks k), hiQ, Category.id_comp]
  have hw₁ : w ≫ b = β ≫ s j := by
    change (m ≫ localOverlapPair u F 𝒰 s hs i j) ≫ b = _
    rw [Category.assoc, localOverlapPair_snd, ← Category.assoc m, hmR]
  have hmX : m ≫ (l i j ≫ x i) = (w ≫ f) ≫ F.prestable.marks k := by
    rw [← Category.assoc, hmL, Category.assoc, hiX, hw₀, Category.assoc]
  have hTransport : m ≫ transportedPoint u F a 𝒰 s hs i j =
      β ≫ s j ≫ F.prestable.marks k := by
    rw [transportedPoint, stableMarkedCechTransport_precomp]
    simpa only [hmX, ← Category.assoc β, ← hw₁] using
      (stableMarkedCechTransport_on_mark u F a w k (by
        rw [Category.assoc, F.prestable.section_eq, Category.comp_id]))
  have hsw₁ : sw ≫ pullback.fst (𝒰.f j) (𝒰.f i) = β :=
    pullbackSymmetry_hom_comp_fst (𝒰.f i) (𝒰.f j)
  have hsw₂ : sw ≫ pullback.snd (𝒰.f j) (𝒰.f i) = α :=
    pullbackSymmetry_hom_comp_snd (𝒰.f i) (𝒰.f j)
  change m ≫ locallySplitTransition u F a 𝒰 s hs i j = sw ≫ m'
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, locallySplitTransition_fst, hmL',
      ← Category.assoc sw, hsw₁]
    apply pullback.hom_ext
    · change (m ≫ transportedChart u F a 𝒰 s hs i j) ≫ x j =
        (β ≫ (localFamily F 𝒰 s j).prestable.marks k) ≫ x j
      rw [Category.assoc, transportedChart_point, hTransport, Category.assoc, hjX]
    · change (m ≫ transportedChart u F a 𝒰 s hs i j) ≫ q j =
        (β ≫ (localFamily F 𝒰 s j).prestable.marks k) ≫ q j
      rw [Category.assoc, transportedChart_over, hmR, Category.assoc, hjQ, Category.comp_id]
  · rw [Category.assoc, locallySplitTransition_snd, ← Category.assoc m, hmL, Category.assoc,
      hiQ, Category.comp_id, Category.assoc, hmR', hsw₂]

private abbrev chartTriple (i j k : 𝒰.I₀) := pullback (l i j) (l i k)

private def tripleFirstBase (i j k : 𝒰.I₀) : chartTriple F 𝒰 s i j k ⟶ 𝒰.X i :=
  pullback.fst (l i j) (l i k) ≫ l i j ≫ q i

private def tripleSecondBase (i j k : 𝒰.I₀) : chartTriple F 𝒰 s i j k ⟶ 𝒰.X j :=
  pullback.fst (l i j) (l i k) ≫ r i j

private def tripleThirdBase (i j k : 𝒰.I₀) : chartTriple F 𝒰 s i j k ⟶ 𝒰.X k :=
  pullback.snd (l i j) (l i k) ≫ r i k

private def triplePoint (i j k : 𝒰.I₀) : chartTriple F 𝒰 s i j k ⟶ F.prestable.curve :=
  pullback.fst (l i j) (l i k) ≫ l i j ≫ x i

private def triplePair (i j k : 𝒰.I₀) : chartTriple F 𝒰 s i j k ⟶ R :=
  pullback.fst (l i j) (l i k) ≫ localOverlapPair u F 𝒰 s hs i j

@[reassoc]
private theorem triplePair_fst (i j k : 𝒰.I₀) :
    triplePair u F 𝒰 s hs i j k ≫ f = tripleFirstBase F 𝒰 s i j k ≫ s i := by
  simp only [triplePair, Category.assoc, localOverlapPair_fst, tripleFirstBase]

@[reassoc]
private theorem triplePair_snd (i j k : 𝒰.I₀) :
    triplePair u F 𝒰 s hs i j k ≫ b = tripleSecondBase F 𝒰 s i j k ≫ s j := by
  simp only [triplePair, Category.assoc, localOverlapPair_snd, tripleSecondBase]

private theorem triplePoint_over (i j k : 𝒰.I₀) :
    triplePoint F 𝒰 s i j k ≫ p = triplePair u F 𝒰 s hs i j k ≫ f := by
  simpa only [triplePoint, triplePair, Category.assoc] using
    congrArg (pullback.fst (l i j) (l i k) ≫ ·) (sourcePoint_over u F 𝒰 s hs i j)

variable (h : StableMarkedCechCocycle u F a)
local notation "t" => locallySplitCartesianTransitions u F a 𝒰 s hs h

@[reassoc]
private theorem localTriple_chart (i j k : 𝒰.I₀) :
    (t).triple i j k ≫ pullback.fst (l j k) (l j i) ≫ l j k =
      pullback.fst (l i j) (l i k) ≫ transportedChart u F a 𝒰 s hs i j := by
  rw [pullback.condition, ← Category.assoc, CartesianOverlapTransitions.triple_snd,
    Category.assoc]
  exact congrArg (pullback.fst (l i j) (l i k) ≫ ·)
    (locallySplitTransition_fst u F a 𝒰 s hs i j)

@[reassoc]
private theorem localTriple_firstBase (i j k : 𝒰.I₀) :
    (t).triple i j k ≫ tripleFirstBase F 𝒰 s j k i = tripleSecondBase F 𝒰 s i j k := by
  simpa only [tripleFirstBase, tripleSecondBase, Category.assoc, transportedChart_over] using
    congrArg (· ≫ q j) (localTriple_chart u F a 𝒰 s hs h i j k)

@[reassoc]
private theorem localTriple_secondBase (i j k : 𝒰.I₀) :
    (t).triple i j k ≫ tripleSecondBase F 𝒰 s j k i = tripleThirdBase F 𝒰 s i j k := by
  unfold tripleSecondBase tripleThirdBase CartesianOverlapTransitions.triple
  rw [← Category.assoc, pullback.lift_fst, pullback.lift_snd]

@[reassoc]
private theorem localTriple_thirdBase (i j k : 𝒰.I₀) :
    (t).triple i j k ≫ tripleThirdBase F 𝒰 s j k i = tripleFirstBase F 𝒰 s i j k := by
  unfold tripleThirdBase tripleFirstBase
  rw [← Category.assoc, CartesianOverlapTransitions.triple_snd, Category.assoc]
  exact congrArg (pullback.fst (l i j) (l i k) ≫ ·)
    (locallySplitTransition_snd u F a 𝒰 s hs i j)

@[reassoc]
private theorem localTriple_point (i j k : 𝒰.I₀) :
    (t).triple i j k ≫ triplePoint F 𝒰 s j k i =
      stableMarkedCechTransport u F a (triplePair u F 𝒰 s hs i j k)
        (triplePoint F 𝒰 s i j k) (triplePoint_over u F 𝒰 s hs i j k) := by
  unfold triplePoint
  rw [localTriple_chart_assoc, transportedChart_point, transportedPoint,
    stableMarkedCechTransport_precomp]
  rfl

private theorem localTriple_hom_ext {Z : Scheme.{0}} (i j k : 𝒰.I₀)
    {v w : Z ⟶ chartTriple F 𝒰 s i j k}
    (h₀ : v ≫ tripleFirstBase F 𝒰 s i j k = w ≫ tripleFirstBase F 𝒰 s i j k)
    (h₁ : v ≫ tripleSecondBase F 𝒰 s i j k = w ≫ tripleSecondBase F 𝒰 s i j k)
    (h₂ : v ≫ tripleThirdBase F 𝒰 s i j k = w ≫ tripleThirdBase F 𝒰 s i j k)
    (hx : v ≫ triplePoint F 𝒰 s i j k = w ≫ triplePoint F 𝒰 s i j k) :
    v = w := by
  let j₀ := pullback.fst (l i j) (l i k)
  let k₀ := pullback.snd (l i j) (l i k)
  have hl : v ≫ j₀ ≫ l i j = w ≫ j₀ ≫ l i j := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, j₀, triplePoint] using hx
    · change (v ≫ j₀ ≫ l i j) ≫ q i = (w ≫ j₀ ≫ l i j) ≫ q i
      simpa only [Category.assoc, j₀, tripleFirstBase] using h₀
  have hbase : j₀ ≫ l i j = k₀ ≫ l i k := pullback.condition
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa only [Category.assoc, j₀] using hl
    · simpa only [Category.assoc, tripleSecondBase] using h₁
  · apply pullback.hom_ext
    · simpa only [Category.assoc, ← hbase, k₀] using hl
    · simpa only [Category.assoc, tripleThirdBase] using h₂

private theorem stableMarkedCechTransport_congr_point {V : Scheme.{0}} (w : V ⟶ R)
    {v z : V ⟶ F.prestable.curve} (hv : v ≫ p = w ≫ f) (hz : z ≫ p = w ≫ f)
    (e : v = z) : stableMarkedCechTransport u F a w v hv =
      stableMarkedCechTransport u F a w z hz := by
  subst z
  rfl

include h in
private theorem stableMarkedCechTransport_cycle {V : Scheme.{0}}
    (w₀₁ w₁₂ w₂₀ : V ⟶ R) (h₁ : w₀₁ ≫ b = w₁₂ ≫ f)
    (h₂ : w₁₂ ≫ b = w₂₀ ≫ f) (h₀ : w₂₀ ≫ b = w₀₁ ≫ f)
    (x₀ : V ⟶ F.prestable.curve) (hx₀ : x₀ ≫ p = w₀₁ ≫ f) :
    let x₁ := stableMarkedCechTransport u F a w₀₁ x₀ hx₀
    let hx₁ := (stableMarkedCechTransport_over u F a w₀₁ x₀ hx₀).trans h₁
    let x₂ := stableMarkedCechTransport u F a w₁₂ x₁ hx₁
    let hx₂ := (stableMarkedCechTransport_over u F a w₁₂ x₁ hx₁).trans h₂
    stableMarkedCechTransport u F a w₂₀ x₂ hx₂ = x₀ := by
  have heq₀₁ : (w₀₁ ≫ f) ≫ u = (w₀₁ ≫ b) ≫ u := by
    simp only [Category.assoc, pullback.condition]
  have heq₁₂ : (w₁₂ ≫ f) ≫ u = (w₁₂ ≫ b) ≫ u := by
    simp only [Category.assoc, pullback.condition]
  let w₀₂ : V ⟶ R := pullback.lift (w₀₁ ≫ f) (w₁₂ ≫ b)
    (heq₀₁.trans (by simpa only [h₁] using heq₁₂))
  let w₀₀ : V ⟶ R := pullback.lift (w₀₁ ≫ f) (w₀₁ ≫ f) rfl
  have hf₀₂ : w₀₂ ≫ f = w₀₁ ≫ f := pullback.lift_fst _ _ _
  have hb₀₂ : w₀₂ ≫ b = w₁₂ ≫ b := pullback.lift_snd _ _ _
  have hf₀₀ : w₀₀ ≫ f = w₀₁ ≫ f := pullback.lift_fst _ _ _
  have hb₀₀ : w₀₀ ≫ b = w₀₁ ≫ f := pullback.lift_snd _ _ _
  let x₁ := stableMarkedCechTransport u F a w₀₁ x₀ hx₀
  have hx₁ : x₁ ≫ p = w₁₂ ≫ f := (stableMarkedCechTransport_over u F a w₀₁ x₀ hx₀).trans h₁
  let x₂ := stableMarkedCechTransport u F a w₁₂ x₁ hx₁
  have hx₂ : x₂ ≫ p = w₂₀ ≫ f := (stableMarkedCechTransport_over u F a w₁₂ x₁ hx₁).trans h₂
  let y₂ := stableMarkedCechTransport u F a w₀₂ x₀ (hx₀.trans hf₀₂.symm)
  have hx₂y₂ : x₂ = y₂ :=
    stableMarkedCechTransport_triangle u F a h w₀₁ w₁₂ w₀₂ h₁ hb₀₂.symm hf₀₂.symm x₀ hx₀
  have hy₂ : y₂ ≫ p = w₂₀ ≫ f := by rw [← hx₂y₂, hx₂]
  change stableMarkedCechTransport u F a w₂₀ x₂ hx₂ = x₀
  calc
    _ = stableMarkedCechTransport u F a w₂₀ y₂ hy₂ :=
      stableMarkedCechTransport_congr_point u F a w₂₀ hx₂ hy₂ hx₂y₂
    _ = stableMarkedCechTransport u F a w₀₀ x₀ (hx₀.trans hf₀₀.symm) :=
      stableMarkedCechTransport_triangle u F a h w₀₂ w₂₀ w₀₀ (hb₀₂.trans h₂)
        (h₀.trans hb₀₀.symm) (hf₀₂.trans hf₀₀.symm) x₀ (hx₀.trans hf₀₂.symm)
    _ = x₀ := stableMarkedCechTransport_diagonal u F a h w₀₀ (hf₀₀.trans hb₀₀.symm) x₀ _

/-- The original threefold Čech compatibility implies the cyclic gluing
equation on the three actual open restrictions. -/
theorem locallySplitCartesianTransitions_cocycle (i j k : 𝒰.I₀) :
    (t).triple i j k ≫ (t).triple j k i ≫ (t).triple k i j = 𝟙 _ := by
  apply localTriple_hom_ext F 𝒰 s i j k
  · simp only [Category.assoc, Category.id_comp, localTriple_firstBase,
      localTriple_secondBase, localTriple_thirdBase]
  · simp only [Category.assoc, Category.id_comp, localTriple_firstBase,
      localTriple_secondBase, localTriple_thirdBase]
  · simp only [Category.assoc, Category.id_comp, localTriple_firstBase,
      localTriple_secondBase, localTriple_thirdBase]
  · let v₀₁ := (t).triple i j k
    let v₁₂ := (t).triple j k i
    let v₂₀ := (t).triple k i j
    let w₀₁ := triplePair u F 𝒰 s hs i j k
    let w₁₂ := v₀₁ ≫ triplePair u F 𝒰 s hs j k i
    let w₂₀ := (v₀₁ ≫ v₁₂) ≫ triplePair u F 𝒰 s hs k i j
    let x₀ := triplePoint F 𝒰 s i j k
    have h₁ : w₀₁ ≫ b = w₁₂ ≫ f := by
      simp only [w₀₁, w₁₂, v₀₁, Category.assoc, triplePair_fst, triplePair_snd,
        localTriple_firstBase_assoc]
    have h₂ : w₁₂ ≫ b = w₂₀ ≫ f := by
      simp only [w₁₂, w₂₀, v₀₁, v₁₂, Category.assoc, triplePair_fst, triplePair_snd,
        localTriple_firstBase_assoc]
    have h₀ : w₂₀ ≫ b = w₀₁ ≫ f := by
      simp only [w₂₀, w₀₁, v₀₁, v₁₂, Category.assoc, triplePair_fst, triplePair_snd,
        localTriple_secondBase_assoc, localTriple_thirdBase_assoc]
    have hx₀ : x₀ ≫ p = w₀₁ ≫ f := triplePoint_over u F 𝒰 s hs i j k
    have hx₁ : v₀₁ ≫ triplePoint F 𝒰 s j k i =
        stableMarkedCechTransport u F a w₀₁ x₀ hx₀ := localTriple_point u F a 𝒰 s hs h i j k
    have hx₂ : (v₀₁ ≫ v₁₂) ≫ triplePoint F 𝒰 s k i j =
        stableMarkedCechTransport u F a w₁₂
          (stableMarkedCechTransport u F a w₀₁ x₀ hx₀)
          ((stableMarkedCechTransport_over u F a w₀₁ x₀ hx₀).trans h₁) := by
      rw [Category.assoc, localTriple_point u F a 𝒰 s hs h j k i,
        stableMarkedCechTransport_precomp]
      exact stableMarkedCechTransport_congr_point u F a w₁₂ _ _ hx₁
    change (v₀₁ ≫ v₁₂ ≫ v₂₀) ≫ x₀ = 𝟙 _ ≫ x₀
    rw [Category.id_comp, ← Category.assoc v₀₁, Category.assoc (v₀₁ ≫ v₁₂)]
    have hx₃ := localTriple_point u F a 𝒰 s hs h k i j
    change v₂₀ ≫ x₀ = _ at hx₃
    rw [hx₃, stableMarkedCechTransport_precomp]
    exact (stableMarkedCechTransport_congr_point u F a w₂₀ _ _ hx₂).trans
      (stableMarkedCechTransport_cycle u F a h w₀₁ w₁₂ w₂₀ h₁ h₂ h₀ x₀ hx₀)

/-- Glue the stable marked families pulled back along a Zariski cover's
actual sections, using the transition induced by the given Čech datum. -/
def locallySplitStableMarkedFamily : StableMarkedCurveFamily S g n :=
  cartesianEffectiveDescentFamily 𝒰 (localFamily F 𝒰 s) (t)
    (locallySplitCartesianTransitions_cocycle u F a 𝒰 s hs h)
    (locallySplitCartesianTransitions_marks u F a 𝒰 s hs h)

/-- Pulling the descended family back to a section chart recovers the
original family on that chart, with all of its given marks. -/
def locallySplitStableMarkedFamily_iso (i : 𝒰.I₀) :
    localFamily F 𝒰 s i ≅
      cartesianStableFamily (locallySplitStableMarkedFamily u F a 𝒰 s hs h) (𝒰.f i) :=
  cartesianEffectiveDescentFamily_iso 𝒰 (localFamily F 𝒰 s) (t)
    (locallySplitCartesianTransitions_cocycle u F a 𝒰 s hs h)
    (locallySplitCartesianTransitions_marks u F a 𝒰 s hs h) i

/-- On each actual double overlap the two local identifications recover
exactly the prescribed transition of the original family. -/
theorem locallySplitStableMarkedFamily_overlap (i j : 𝒰.I₀) :
    let P := (locallySplitStableMarkedFamily u F a 𝒰 s hs h).prestable.projection
    l i j ≫ (locallySplitStableMarkedFamily_iso u F a 𝒰 s hs h i).hom.iso.hom ≫
        pullback.fst P (𝒰.f i) =
      (t).map i j ≫ l j i ≫ (locallySplitStableMarkedFamily_iso u F a 𝒰 s hs h j).hom.iso.hom ≫
        pullback.fst P (𝒰.f j) :=
  cartesianEffectiveDescentFamily_overlap 𝒰 (localFamily F 𝒰 s) (t)
    (locallySplitCartesianTransitions_cocycle u F a 𝒰 s hs h)
    (locallySplitCartesianTransitions_marks u F a 𝒰 s hs h) i j

/-- The transition on any test scheme over a chart overlap is evaluation
of the original Čech map on the corresponding actual two base maps. -/
theorem locallySplitCartesianTransitions_point {V : Scheme.{0}} (i j : 𝒰.I₀)
    (v : V ⟶ O i j) (w : V ⟶ R) (hw₀ : w ≫ f = v ≫ l i j ≫ q i ≫ s i)
    (hw₁ : w ≫ b = v ≫ r i j ≫ s j) :
    let z := v ≫ l i j ≫ x i
    ∃ hz : z ≫ p = w ≫ f,
      v ≫ (t).map i j ≫ l j i ≫ x j = stableMarkedCechTransport u F a w z hz := by
  dsimp only
  have hw : w = v ≫ localOverlapPair u F 𝒰 s hs i j := by
    apply pullback.hom_ext
    · simp only [Category.assoc, localOverlapPair_fst, hw₀]
    · simp only [Category.assoc, localOverlapPair_snd, hw₁]
  subst w
  have hz : (v ≫ l i j ≫ x i) ≫ p =
      (v ≫ localOverlapPair u F 𝒰 s hs i j) ≫ f := by
    simpa only [Category.assoc] using
      congrArg (v ≫ ·) (sourcePoint_over u F 𝒰 s hs i j)
  refine ⟨hz, ?_⟩
  change v ≫ locallySplitTransition u F a 𝒰 s hs i j ≫ l j i ≫ x j = _
  rw [locallySplitTransition_fst_assoc, transportedChart_point, transportedPoint,
    stableMarkedCechTransport_precomp]

end WP.AlgebraicGeometry.MarkedCurves
