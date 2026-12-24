import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningAngularIdentification
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.KernelMeasurability

/-! The full first split of the same opening tree, retaining both actual
finite subtrees and the original ordered child angles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal Classical

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common
open WP.V5.Brownian.BC.OpeningHead

abbrev OpeningFirstBranch := Pair × FiniteTree × FiniteTree

private def nilTree : FiniteTree := ⟨.nil, 0⟩

/-- Deleting the first cubic vertex leaves exactly its original two
angular subtrees. The one-edge case has no vertex and is excluded by
`2 ≤ N` in the finite law. -/
def openingFirstBranch : FiniteTree → OpeningFirstBranch
  | ⟨.nil, _⟩ => ((0, 0), nilTree, nilTree)
  | ⟨.node () l r, x⟩ =>
      (firstAngles l r x, ⟨l, leftCoordinates l r x⟩, ⟨r, rightCoordinates l r x⟩)

theorem openingFirstBranch_measurable : Measurable openingFirstBranch := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  cases s with
  | nil => exact measurable_const
  | node u l r =>
    cases u
    exact (WP.V5.BC.measurable_firstAngles l r).prodMk
      (((WP.V5.BC.measurable_sigma_inclusion l).comp (WP.V5.BC.measurable_leftCoordinates l r)).prodMk
      ((WP.V5.BC.measurable_sigma_inclusion r).comp (WP.V5.BC.measurable_rightCoordinates l r)))

/-- The actual angular measure with the exact nonroot leaf count, before
normalization. At type zero this is the original `finiteCellSum`. -/
def openingSizeCells (θ : ℝ) (N : ℕ) : Measure FiniteTree :=
  Measure.sum fun s : Shape => if s.numLeaves = N then (cellMeasure θ s).map (Sigma.mk s) else 0

private theorem openingSizeCells_apply (θ : ℝ) (N : ℕ) (B : Set FiniteTree) (hB : MeasurableSet B) :
    openingSizeCells θ N B = ∑' s : Shape, if s.numLeaves = N then cellMeasure θ s (Sigma.mk s ⁻¹' B) else 0 := by
  rw [openingSizeCells, Measure.sum_apply _ hB]
  apply tsum_congr
  intro s
  by_cases hs : s.numLeaves = N
  · rw [ite_eq_left hs, ite_eq_left hs, Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) hB]
  · simp [hs]

theorem openingSizeCells_fixedSize (θ : ℝ) (N : ℕ) :
    fixedSizeTreeMeasure θ N = (treeCoefficient N θ)⁻¹ • openingSizeCells θ N := rfl

private theorem measurable_openingSizeCells_apply (N : ℕ) {B : Set FiniteTree} (hB : MeasurableSet B) :
    Measurable (fun θ => openingSizeCells θ N B) := by
  simp_rw [openingSizeCells_apply _ N B hB]
  apply Measurable.tsum
  intro s
  by_cases hs : s.numLeaves = N
  · simp only [ite_eq_left hs]
    exact (Measure.measurable_coe ((WP.V5.BC.measurable_sigma_inclusion s) hB)).comp
      (Common.Followup.measurable_cellMeasure s)
  · simp only [ite_eq_right hs]
    exact measurable_const

def openingHeadDomain : Set Pair := {p | 0 < p.1+p.2 ∧ p.1+p.2 < Real.pi}

private theorem measurableSet_openingHeadDomain : MeasurableSet openingHeadDomain :=
  (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
    (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)

private theorem opening_shape_branch_rectangle (l r : Shape) {A : Set Pair} {B C : Set FiniteTree}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (((cellMeasure 0 (.node () l r)).map (Sigma.mk (.node () l r))).map openingFirstBranch)
      (A ×ˢ (B ×ˢ C)) =
      ∫⁻ p in A ∩ openingHeadDomain,
        cellMeasure p.1 l (Sigma.mk l ⁻¹' B) * cellMeasure p.2 r (Sigma.mk r ⁻¹' C) := by
  let T := WP.V5.BC.splitBranch l r
  let e (q : Pair × Coordinates l × Coordinates r) : OpeningFirstBranch :=
    (q.1, ⟨l,q.2.1⟩, ⟨r,q.2.2⟩)
  have he : Measurable e := measurable_fst.prodMk
    (((WP.V5.BC.measurable_sigma_inclusion l).comp (measurable_fst.comp measurable_snd)).prodMk
      ((WP.V5.BC.measurable_sigma_inclusion r).comp (measurable_snd.comp measurable_snd)))
  have hEq : openingFirstBranch ∘ Sigma.mk (.node () l r) = e ∘ T := by
    funext x
    change (firstAngles l r x, ⟨l, leftCoordinates l r x⟩, ⟨r, rightCoordinates l r x⟩) = e (T x)
    rw [WP.V5.BC.splitBranch_apply]
    rfl
  rw [Measure.map_map openingFirstBranch_measurable (WP.V5.BC.measurable_sigma_inclusion _), hEq,
    ← Measure.map_map he T.measurable, ← legacy_cellMeasure, WP.V5.BC.map_cellMeasure_splitBranch,
    Measure.map_apply he (hA.prod (hB.prod hC)), Measure.restrict_apply (he (hA.prod (hB.prod hC))),
    Measure.prod_apply ((he (hA.prod (hB.prod hC))).inter (WP.V5.BC.measurableSet_branchDomain 0 l r)),
    ← lintegral_indicator (hA.inter measurableSet_openingHeadDomain)]
  apply lintegral_congr
  intro p
  rw [indicator_apply]
  by_cases hp : p ∈ A ∩ openingHeadDomain
  · rw [ite_eq_left hp]
    have hFib : Prod.mk p ⁻¹' ((e ⁻¹' (A ×ˢ (B ×ˢ C))) ∩ WP.V5.BC.branchDomain 0 l r) =
        ((Sigma.mk l ⁻¹' B) ∩ {x | WP.V5.BC.Admissible p.1 l x}) ×ˢ
          ((Sigma.mk r ⁻¹' C) ∩ {x | WP.V5.BC.Admissible p.2 r x}) := by
      ext x
      have hp' : 0 < p.1+p.2 ∧ p.1+p.2 < Real.pi := hp.2
      simp only [e, mem_preimage, mem_inter_iff, mem_prod, WP.V5.BC.branchDomain, mem_ofPred_eq,
        hp.1, hp'.1, hp'.2, le_rfl, Real.pi_pos, true_and]
      tauto
    rw [hFib, Measure.prod_prod, ← legacy_cellMeasure, ← legacy_cellMeasure,
      WP.V5.BC.cellMeasure_apply _ _ _ ((WP.V5.BC.measurable_sigma_inclusion l) hB),
      WP.V5.BC.cellMeasure_apply _ _ _ ((WP.V5.BC.measurable_sigma_inclusion r) hC)]
  · rw [ite_eq_right hp]
    have hFib : Prod.mk p ⁻¹' ((e ⁻¹' (A ×ˢ (B ×ˢ C))) ∩ WP.V5.BC.branchDomain 0 l r) = ∅ := by
      ext x
      simp only [e, mem_preimage, mem_inter_iff, mem_prod, WP.V5.BC.branchDomain, mem_ofPred_eq,
        mem_empty_iff_false,iff_false]
      intro hx
      exact hp ⟨hx.1.1,hx.2.2.2.1,hx.2.2.2.2.1⟩
    rw [hFib, measure_empty]

/-- Exact factorization after the first cut, queried at one prescribed
left leaf count. The two subtrees are kept in their original coordinate
cells, so arbitrary measurable tests of either subtree are allowed. -/
theorem original_opening_first_branch_size_rectangle (N k : ℕ) (hN : 2 ≤ N) (hk : k ≤ N)
    (A : Set Pair) (B C : Set FiniteTree)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    ((fixedSizeTreeMeasure 0 N).map openingFirstBranch)
      (A ×ˢ ((B ∩ {t | t.1.numLeaves = k}) ×ˢ C)) =
      (treeCoefficient N 0)⁻¹ * ∫⁻ p in A ∩ openingHeadDomain,
        openingSizeCells p.1 k B * openingSizeCells p.2 (N-k) C := by
  let J := B ∩ {t : FiniteTree | t.1.numLeaves = k}
  have hJ : MeasurableSet J := hB.inter (CoefficientRoot.measurableSet_nonrootSize k)
  let R := A ×ˢ (J ×ˢ C)
  have hR : MeasurableSet R := hA.prod (hJ.prod hC)
  rw [openingSizeCells_fixedSize, Measure.map_smul _ openingFirstBranch_measurable.aemeasurable,
    Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [openingSizeCells, Measure.map_sum openingFirstBranch_measurable.aemeasurable, Measure.sum_apply _ hR,
    CoefficientRoot.actual_shape_tsum_split]
  have hNil : (BinaryTree.nil : Shape).numLeaves ≠ N := by
    simp only [BinaryTree.numLeaves]
    omega
  simp only [ite_eq_right hNil, Measure.map_zero, Measure.coe_zero, Pi.zero_apply, zero_add]
  let L (l : Shape) (p : Pair) :=
    if l.numLeaves = k then cellMeasure p.1 l (Sigma.mk l ⁻¹' B) else 0
  let U (r : Shape) (p : Pair) :=
    if r.numLeaves = N-k then cellMeasure p.2 r (Sigma.mk r ⁻¹' C) else 0
  have hTerm (l r : Shape) :
      (Measure.map openingFirstBranch (if (BinaryTree.node () l r).numLeaves = N then
        Measure.map (Sigma.mk (.node () l r)) (cellMeasure 0 (.node () l r)) else 0)) R =
      ∫⁻ p in A ∩ openingHeadDomain, L l p * U r p := by
    simp only [BinaryTree.numLeaves]
    by_cases hs : l.numLeaves+r.numLeaves = N
    · rw [ite_eq_left hs, opening_shape_branch_rectangle l r hA hJ hC]
      by_cases hl : l.numLeaves = k
      · have hr : r.numLeaves = N-k := by omega
        have hSet : Sigma.mk l ⁻¹' J = Sigma.mk l ⁻¹' B := by ext x; simp [J,hl]
        simp only [hSet,L,U,ite_eq_left hl,ite_eq_left hr]
      · have hSet : Sigma.mk l ⁻¹' J = ∅ := by ext x; simp [J,hl]
        simp [hSet,L,hl]
    · rw [ite_eq_right hs, Measure.map_zero, Measure.coe_zero, Pi.zero_apply]
      by_cases hl : l.numLeaves = k
      · have hr : r.numLeaves ≠ N-k := by omega
        simp [U,hr]
      · simp [L,hl]
  simp_rw [hTerm]
  have hL (l : Shape) : Measurable (L l) := by
    unfold L
    split_ifs
    · exact ((Measure.measurable_coe ((WP.V5.BC.measurable_sigma_inclusion l) hB)).comp
        (Common.Followup.measurable_cellMeasure l)).comp measurable_fst
    · exact measurable_const
  have hU (r : Shape) : Measurable (U r) := by
    unfold U
    split_ifs
    · exact ((Measure.measurable_coe ((WP.V5.BC.measurable_sigma_inclusion r) hC)).comp
        (Common.Followup.measurable_cellMeasure r)).comp measurable_snd
    · exact measurable_const
  have hInt (l : Shape) : (∑' r : Shape, ∫⁻ p in A ∩ openingHeadDomain, L l p * U r p) =
      ∫⁻ p in A ∩ openingHeadDomain, ∑' r : Shape, L l p * U r p :=
    (lintegral_tsum (fun r => ((hL l).mul (hU r)).aemeasurable)).symm
  simp_rw [hInt]
  have hJoint (l : Shape) : Measurable (fun p : Pair => ∑' r : Shape, L l p * U r p) :=
    Measurable.tsum (fun r => (hL l).mul (hU r))
  have hTotal : (∑' l : Shape, ∫⁻ p in A ∩ openingHeadDomain, ∑' r : Shape, L l p * U r p) =
      ∫⁻ p in A ∩ openingHeadDomain, ∑' l : Shape, ∑' r : Shape, L l p * U r p :=
    (lintegral_tsum (fun l => (hJoint l).aemeasurable)).symm
  rw [hTotal]
  apply lintegral_congr
  intro p
  rw [openingSizeCells_apply _ _ _ hB, openingSizeCells_apply _ _ _ hC]
  change (∑' l : Shape, ∑' r : Shape, L l p * U r p) = (∑' l : Shape, L l p) * ∑' r : Shape, U r p
  calc
    _ = ∑' l : Shape, L l p * ∑' r : Shape, U r p :=
      tsum_congr fun _ => ENNReal.tsum_mul_left
    _ = _ := ENNReal.tsum_mul_right

private theorem openingSizeCells_mass (θ : ℝ) (m : ℕ) : openingSizeCells θ m univ = treeCoefficient m θ := by
  rw [openingSizeCells_apply _ _ _ MeasurableSet.univ]
  simp only [preimage_univ, treeCoefficient]

theorem openingSizeCells_eq_weighted_fixedSize (θ : ℝ) (m : ℕ) :
    openingSizeCells θ m = treeCoefficient m θ • fixedSizeTreeMeasure θ m := by
  rw [openingSizeCells_fixedSize, smul_smul]
  by_cases h0 : treeCoefficient m θ = 0
  · have hμ : openingSizeCells θ m = 0 := by
      rw [← Measure.measure_univ_eq_zero, openingSizeCells_mass, h0]
    rw [hμ, smul_zero]
  · rw [ENNReal.mul_inv_cancel h0 (CoefficientRoot.actual_treeCoefficient_finite m θ), one_smul]

/-- The actual conditional child law varies measurably with the original
continuous incoming angle. -/
theorem measurable_opening_fixed_size_tree (m : ℕ) :
    Measurable (fun θ => fixedSizeTreeMeasure θ m) := by
  apply Measure.measurable_of_measurable_coe
  intro C hC
  simp only [openingSizeCells_fixedSize, Measure.smul_apply, smul_eq_mul,
    ← openingSizeCells_mass]
  exact (measurable_openingSizeCells_apply m MeasurableSet.univ).inv.mul
    (measurable_openingSizeCells_apply m hC)

/-- At each actual child angle and positive size the conditional measure
has unit mass, including the one-edge child. -/
theorem opening_fixed_size_tree_probability {θ : ℝ} (hθ : θ ∈ Ico 0 Real.pi)
    {m : ℕ} (hm : 0 < m) : IsProbabilityMeasure (fixedSizeTreeMeasure θ m) := by
  have hPos : treeCoefficient m θ ≠ 0 := by
    rw [← Common.legacy_treeCoefficient]
    exact (WP.V5.BC.treeCoefficient_pos θ m hθ hm).ne'
  refine ⟨?_⟩
  rw [openingSizeCells_fixedSize, Measure.smul_apply, smul_eq_mul, openingSizeCells_mass]
  exact ENNReal.inv_mul_cancel hPos (CoefficientRoot.actual_treeCoefficient_finite m θ)

universe u v w
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.Joint

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {Q : AmbientRealization H}
  {hc : CompleteAmbient Q} {S : SourceBundle Q hc} {N : ℕ} {hs : WP.Stable 0 (N+2)}
  {W : ClassicalWPTypeSource S 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}

/-- On the same actual WP sample as the opening, the first two subtrees
have the product of the original finite laws at their two angles and leaf
counts. The angle and size likelihood is the exact finite coefficient
factor, prior to integrating over an arbitrary measurable angle event. -/
theorem original_wp_opening_first_branch_size_rectangle (D : ClassicalFiniteWPDictionary S N hs W F)
    (k : ℕ) (hN : 2 ≤ N) (hk : k ≤ N) (A : Set Pair) (B C : Set FiniteTree)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    ((wpProbability G 0 (N+2)).map (fun X => openingFirstBranch (D.encode X).1))
      (A ×ˢ ((B ∩ {t | t.1.numLeaves = k}) ×ˢ C)) =
      (treeCoefficient N 0)⁻¹ * ∫⁻ p in A ∩ openingHeadDomain,
        ((treeCoefficient k p.1) * (fixedSizeTreeMeasure p.1 k) B) *
          ((treeCoefficient (N-k) p.2) * (fixedSizeTreeMeasure p.2 (N-k)) C) := by
  have hm : Measurable (fun X => (D.encode X).1) := measurable_fst.comp D.measurable_encode
  change ((wpProbability G 0 (N+2)).map (openingFirstBranch ∘ fun X => (D.encode X).1)) _ = _
  rw [← Measure.map_map openingFirstBranch_measurable hm, D.normalized_tree_law,
    original_opening_first_branch_size_rectangle N k hN hk A B C hA hB hC]
  simp_rw [openingSizeCells_eq_weighted_fixedSize, Measure.smul_apply, smul_eq_mul]

end WP.V5.CuspOpening
