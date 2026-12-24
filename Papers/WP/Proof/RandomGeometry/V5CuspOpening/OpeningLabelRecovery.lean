import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningAlignment
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningPureStabilizer
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualBorderedMarkingAction
import Papers.WP.Proof.Local.ActualCutFibres.Holonomy

/-! The actual oriented opening recovers all original labelled data. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.CuspOpening
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.V5.DenseGeometry

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.OpeningHead WP.V5.Brownian.BC.FiniteForestGeometry
open WP.V5.Brownian.BC.FiniteForestCoding WP.V5.Brownian.BC.SideDevelopment
open WP.V5.Brownian.BC.OriginLevelDictionary

local notation "Low" => actualFiniteWPLowerUnipotent
local notation "normTree" => actualFiniteWPNormalizedGeometrySource.realize

private theorem physical_root_pair (x : StrictFiniteTree 0) (d : ℝ) (hd : 0 ≤ d) :
    let R := normTree x
    let g := R.cusps.peripheral.generator 0
    (g : PSL2) = project (openingMatrix 0) ∧
      (openingFoldRepresentation R d hd).hom g = project (openingMatrix d) := by
  intro R g
  constructor
  · have ho := R.leaf_generator 0
    rw [R.rootLabel,foldGenerator,R.geometry.atlas.root_chart,one_mul,inv_one,mul_one] at ho
    have he : openingMatrix 0 = leafTranslationSL := by
      apply Subtype.ext
      simp [openingMatrix,leafTranslationSL]
    rw [he]
    exact ho
  · exact (actual_opening_nonorigin_labelled_generators R d hd 0).trans (ite_eq_left rfl)

set_option maxHeartbeats 1300000 in
-- The word is the inverse of the physically oriented named generator.
private theorem physical_origin_pair (x : StrictFiniteTree 0) (d : ℝ) (hd : 0 ≤ d) :
    let R := normTree x
    let g := R.cusps.peripheral.generator (Fin.last (x.val.1.numLeaves + 1))
    ∃ t : ℝ, 0 ≤ t ∧ (g : PSL2)⁻¹ = project (Low t) ∧
      (openingFoldRepresentation R d hd).hom g⁻¹ = project (Low (t + d)) := by
  obtain ⟨⟨s,z⟩,hz⟩ := x
  let x : StrictFiniteTree 0 := ⟨⟨s,z⟩,hz⟩
  intro R g
  let D := R.geometry.atlas
  let Q := finiteOriginRawRootFrameSL x
  let S := finiteOriginScale x.val
  let t := S * Q 1 0 ^ 2
  let W := actualFiniteShapeTerminalWord s * FreeGroup.of (.inl ())
  let F := finiteRawOriginCornerFrame D (rootVertex (.inl x.val)) 0
  have hQ : Q 0 0 = 0 := by
    unfold Q finiteOriginRawRootFrameSL
    simp [Matrix.SpecialLinearGroup.coe_mul,sideFrameSL,Matrix.mul_apply,Fin.sum_univ_two,
      WP.Geometry.HyperbolicCollar.diagonal_val]
  have hS : 0 < S := actual_finiteOriginScale_positive x
  have ht : 0 ≤ t := mul_nonneg hS.le (sq_nonneg _)
  obtain ⟨w,_,hG,hW⟩ := actual_finite_origin_exact_ordered_period x D
  have hu : FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s,z⟩) W = w := by
    have hi : Function.Injective (fun b : OpeningFoldIndex ⟨s,z⟩ => b.val.val) :=
      fun _ _ h => Subtype.ext (Subtype.ext h)
    apply FreeGroup.map_injective hi
    unfold W
    rw [map_mul,map_mul,hW,actual_finite_shape_terminal_word_address]
    rw [FreeGroup.freeGroupCongr_apply,FreeGroup.map.of,FreeGroup.map.of]
    rfl
  have hF : project Q = F := finite_origin_raw_root_frame_projects x D
  have hC : openingFoldHom D 0 w = F*originHorizontalTranslation (-S)*F⁻¹ := by
    change F⁻¹ * openingFoldHom D 0 w * F = originHorizontalTranslation (-S) at hG
    rw [← hG]
    group
  have hword : actualFiniteShapeWordEquiv z R W = g⁻¹ := by
    change finiteOriginFoldWords R.geometry
      (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s,z⟩) W) = _
    rw [hu]
    exact actual_finite_origin_ordered_period_peripheral_inv x R
      (actualFiniteWPNormalizedRealization x).property.2 w hW
  have hOld : (g : PSL2)⁻¹ = project (Low t) := by
    change (↑g⁻¹ : PSL2) = _
    rw [←hword]
    change openingFoldHom D 0 (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s,z⟩) W) = _
    rw [hu,hC,← hF]
    change project Q * project (unipotent (-S)) * (project Q)⁻¹ = _
    simpa only [map_mul,map_inv,neg_neg,t] using
      congrArg project (actual_finite_wp_lower_unipotent_conjugation Q (-S) hQ)
  let b := actualFiniteShapeWordEquiv z R (actualFiniteShapeTerminalWord s)
  have hB : b * R.cusps.peripheral.generator 0 = g⁻¹ := by
    rw [←hword]
    unfold W
    rw [map_mul,actual_finite_shape_word_equiv_leaf]
    have hh := R.leaf_generator 0
    rw [R.rootLabel] at hh
    exact congrArg (b * ·) (Subtype.ext hh)
  obtain ⟨hr₀,hr⟩ := physical_root_pair x d hd
  have hD : openingMatrix d = openingMatrix 0 * Low d := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [openingMatrix,actualFiniteWPLowerUnipotent,Matrix.SpecialLinearGroup.coe_mul,
        Matrix.mul_apply,Fin.sum_univ_two]
  have hL : Low (t + d) = Low t * Low d := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [actualFiniteWPLowerUnipotent,Matrix.SpecialLinearGroup.coe_mul,
        Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨t,ht,hOld,?_⟩
  rw [←hB,map_mul,opening_ordered_terminal_fixed,hr,hD,hL,map_mul,map_mul,←hOld,
    ←mul_assoc,←hr₀,←Subgroup.coe_mul,hB,Subgroup.coe_inv]

private def namedOpen (x : StrictFiniteTree 0) {d : ℝ} (hd : 0 ≤ d)
    (j : Fin (x.val.1.numLeaves + 2)) : PSL2 :=
  let R := normTree x
  (openingFoldRepresentation R d hd).hom (R.cusps.peripheral.generator j)

private def openingLabel {N : ℕ} (x : StrictFiniteTree 0) (hx : x.val.1.numLeaves = N)
    (p : Equiv.Perm (Fin N)) (j : Fin (N + 2)) : Fin (x.val.1.numLeaves + 2) :=
  Fin.cast (congrArg (fun n => n+2) hx.symm) (labelMap N p j)

private theorem openingLabel_zero {N : ℕ} (x : StrictFiniteTree 0) (hx : x.val.1.numLeaves = N)
    (p : Equiv.Perm (Fin N)) : openingLabel x hx p 0 = 0 := by
  subst N
  rfl

private theorem openingLabel_last {N : ℕ} (x : StrictFiniteTree 0) (hx : x.val.1.numLeaves = N)
    (p : Equiv.Perm (Fin N)) :
    openingLabel x hx p (Fin.last (N+1)) = Fin.last (x.val.1.numLeaves+1) := by
  subst N
  apply Fin.ext
  simp [openingLabel,labelMap]

private theorem openingLabel_injective {N : ℕ} (x : StrictFiniteTree 0)
    (hx : x.val.1.numLeaves = N) (p q : Equiv.Perm (Fin N))
    (h : ∀ j, openingLabel x hx p j = openingLabel x hx q j) : p = q := by
  ext k
  let j : Fin (N + 2) := ⟨k.val + 1, by omega⟩
  have h₀ : j.val ≠ 0 := by simp [j]
  have h₁ : j.val ≠ N + 1 := by dsimp [j]; omega
  have hJ : (⟨j.val-1, by dsimp [j]; omega⟩ : Fin N) = k := by
    apply Fin.ext
    simp [j]
  have he := congrArg Fin.val (h j)
  simp only [openingLabel,Fin.val_cast,labelMap,h₀,h₁,dite_false,hJ] at he
  exact Nat.add_right_cancel he

private theorem openingLabel_detected (x : StrictFiniteTree 0) {d : ℝ} (hd : 0 ≤ d)
    (i j : Fin (x.val.1.numLeaves + 2)) (a b : PSL2)
    (ha : a ∈ (openingFoldHom (normTree x).geometry.atlas d).range)
    (hb : b ∈ (openingFoldHom (normTree x).geometry.atlas d).range)
    (h : a * namedOpen x hd i * a⁻¹ = b * namedOpen x hd j * b⁻¹) : i = j := by
  let R := normTree x
  let f := (openingFoldRepresentation R d hd).hom
  have hm : b⁻¹ * a ∈ f.range := by
    rw [show f.range = _ from openingFoldRepresentation_range R d hd]
    exact (openingFoldHom R.geometry.atlas d).range.mul_mem
      ((openingFoldHom R.geometry.atlas d).range.inv_mem hb) ha
  obtain ⟨c,hc⟩ := hm
  by_contra hn
  apply R.cusps.peripheral.distinct i j hn
  refine ⟨c,Or.inl ?_⟩
  have hi : Function.Injective f := fun _ _ he =>
    (openingDeckMarking R.geometry.atlas (H:=R.geometry.holonomy) d hd).injective (Subtype.ext he)
  apply hi
  rw [map_mul,map_mul,map_inv,hc]
  change namedOpen x hd j = b⁻¹ * a * namedOpen x hd i * (b⁻¹ * a)⁻¹
  calc
    _ = b⁻¹ * (b * namedOpen x hd j * b⁻¹) * b := by group
    _ = _ := by rw [←h]; group

set_option maxHeartbeats 1400000 in
-- The opening labels include the physical last origin and the first root.
private theorem physical_codes_equal {N : ℕ} (hN : 2 ≤ N)
    (x y : StrictFiniteTree 0) (hx : x.val.1.numLeaves = N) (hy : y.val.1.numLeaves = N)
    (p q : Equiv.Perm (Fin N)) {d : ℝ} (hd : 0 < d)
    (a : PSL2) (hG : (openingFoldHom (normTree x).geometry.atlas d).range.map
      (MulAut.conj a).toMonoidHom = (openingFoldHom (normTree y).geometry.atlas d).range)
    (hLabels : ∀ j, ∃ b ∈ (openingFoldHom (normTree y).geometry.atlas d).range,
      a * namedOpen x hd.le (openingLabel x hx p j) * a⁻¹ =
        b * namedOpen y hd.le (openingLabel y hy q j) * b⁻¹) :
    x = y ∧ p = q := by
  obtain ⟨t,ht,ht₀,htd⟩ := physical_origin_pair x d hd.le
  obtain ⟨u,hu,hu₀,hud⟩ := physical_origin_pair y d hd.le
  obtain ⟨hx₀,hxd⟩ := physical_root_pair x d hd.le
  obtain ⟨hy₀,hyd⟩ := physical_root_pair y d hd.le
  obtain ⟨c,hc,hc'⟩ := hLabels 0
  rw [openingLabel_zero,openingLabel_zero] at hc'
  unfold namedOpen at hc'
  rw [hxd,hyd] at hc'
  obtain ⟨b,hb,hb'⟩ := hLabels (Fin.last (N+1))
  rw [openingLabel_last,openingLabel_last] at hb'
  have hL := congrArg Inv.inv hb'
  unfold namedOpen at hL
  simp only [mul_inv_rev,inv_inv,←map_inv,htd,hud,←mul_assoc] at hL
  obtain ⟨he,ha,_,hOld⟩ := opening_alignment_of_root_and_origin x y (normTree x) (normTree y)
    (hx.symm ▸ hN) (hy.symm ▸ hN) hd (add_pos_of_nonneg_of_pos ht hd)
    (add_pos_of_nonneg_of_pos hu hd) a hG ⟨c,hc,hc'⟩ ⟨b,hb,hL⟩
  have he' : t = u := add_right_cancel he
  have hxy : x = y := by
    apply actual_finite_tree_injective_of_psl_cusp_conjugacy x y (normTree x) (normTree y)
      (hx.symm ▸ hN) (hy.symm ▸ hN) 1
    · have hi : (MulAut.conj (1:PSL2)).toMonoidHom = MonoidHom.id PSL2 := by
        ext x
        simp
      rw [hi,Subgroup.map_id]
      exact hOld
    · refine ⟨1,?_⟩
      rw [Subgroup.coe_one,one_mul,one_mul,inv_one,mul_one,mul_one]
      apply inv_injective
      exact ht₀.trans ((congrArg (fun w => project (Low w)) he').trans hu₀.symm)
    · refine ⟨1,?_⟩
      rw [Subgroup.coe_one,one_mul,one_mul,inv_one,mul_one,mul_one]
      exact hx₀.trans hy₀.symm
  subst y
  refine ⟨rfl,openingLabel_injective x hx p q ?_⟩
  intro j
  obtain ⟨e,he₁,he₂⟩ := hLabels j
  exact openingLabel_detected x hd.le _ _ a e ha he₁ he₂

private theorem same_physical_opening
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    {ρ σ : BorderedWP.MarkedRepresentation P L}
    (h : BorderedWP.toModuli ρ = BorderedWP.toModuli σ) (X Y : Fin n → PSL2)
    (hX : ∀ j, ∃ b ∈ ρ.val.hom.range, ρ.val.hom (P.generator j) = b * X j * b⁻¹)
    (hY : ∀ j, ∃ b ∈ σ.val.hom.range, σ.val.hom (P.generator j) = b * Y j * b⁻¹) :
    ∃ a : PSL2, ρ.val.hom.range.map (MulAut.conj a).toMonoidHom = σ.val.hom.range ∧
      ∀ j, ∃ b ∈ σ.val.hom.range, a * X j * a⁻¹ = b * Y j * b⁻¹ := by
  obtain ⟨α,hα,u,hu⟩ := (BorderedWP.bordered_toModuli_eq_iff_markingOrbit _ _ ρ σ).mp h
  let a := u⁻¹
  have he : ρ.val.hom.range.map (MulAut.conj a).toMonoidHom = σ.val.hom.range :=
    WP.V5.ActualCutFibres.range_conjugacy_of_precomposition ρ.val σ.val α u hu
  refine ⟨a,he,?_⟩
  intro j
  obtain ⟨b,hb,hb'⟩ := hX j
  obtain ⟨c,hc,hc'⟩ := hY j
  obtain ⟨v,hv⟩ := hα.1 j
  let w := ρ.val.hom v * b
  let z := a * w * a⁻¹
  have hz : z ∈ σ.val.hom.range := by
    rw [←he]
    exact ⟨w,ρ.val.hom.range.mul_mem ⟨v,rfl⟩ hb,rfl⟩
  refine ⟨z⁻¹ * c,σ.val.hom.range.mul_mem (σ.val.hom.range.inv_mem hz) hc,?_⟩
  rw [hu,hv,map_mul,map_mul,map_inv,hb'] at hc'
  calc
    _ = z⁻¹ * (u⁻¹ * (ρ.val.hom v * (b * X j * b⁻¹) * (ρ.val.hom v)⁻¹) * u) * z := by
      unfold z a w
      group
    _ = _ := by rw [hc']; group

open MeasureTheory
open scoped ENNReal

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry Ψ}
  {H : HyperbolicCurveGeometry G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N + 2)} {W : ClassicalWPTypeSource B 0 (N + 2) hs}
  (J : ClassicalBorderedTypeSource W) {r : ℝ} (hr : 0 < r)

set_option maxHeartbeats 1500000 in
-- All peripheral conjugators are allowed to be different.
/-- A single unmarked positive opening determines the entire strict
tree, all angles, and the original permutation of nonroot labels. -/
theorem positive_opening_recovers_labels (hN : 2 ≤ N)
    (i j : ActualFiniteWPLabelledShape N) (z : ActualFiniteWPStrictShapeCell i)
    (w : ActualFiniteWPStrictShapeCell j)
    {X : G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) r)}
    (hz : PositiveDegreeOneOpeningGeometry J hr i z X)
    (hw : PositiveDegreeOneOpeningGeometry J hr j w X) :
    actualFiniteWPLabelledShapeCode i z = actualFiniteWPLabelledShapeCode j w := by
  obtain ⟨ρ,hρ,hG,hp⟩ := hz
  obtain ⟨σ,hσ,hH,hq⟩ := hw
  have he : BorderedWP.toModuli ρ = BorderedWP.toModuli σ :=
    (J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hr.le)).injective (hρ.trans hσ.symm)
  let x : StrictFiniteTree 0 := ⟨⟨i.1.val,z.val⟩,z.property⟩
  let y : StrictFiniteTree 0 := ⟨⟨j.1.val,w.val⟩,w.property⟩
  let d := openingStrength r
  have hd : 0 < d := openingStrength_pos hr
  let E (t : StrictFiniteTree 0) := (openingFoldRepresentation (normTree t) d hd.le).hom
  have hconj := same_physical_opening he
    (fun k => namedOpen x hd.le (openingLabel x i.1.property i.2 k))
    (fun k => namedOpen y hd.le (openingLabel y j.1.property j.2 k))
  have h₁ (k : Fin (N + 2)) : ∃ b ∈ ρ.val.hom.range,
      ρ.val.hom (W.referencePeripheral.generator k) =
        b * namedOpen x hd.le (openingLabel x i.1.property i.2 k) * b⁻¹ := by
    obtain ⟨b,hb⟩ := hp k
    refine ⟨E x b,?_,?_⟩
    · rw [hG,←openingFoldRepresentation_range]
      exact ⟨b,rfl⟩
    · rw [hb,map_mul,map_mul,map_inv]
      rfl
  have h₂ (k : Fin (N + 2)) : ∃ b ∈ σ.val.hom.range,
      σ.val.hom (W.referencePeripheral.generator k) =
        b * namedOpen y hd.le (openingLabel y j.1.property j.2 k) * b⁻¹ := by
    obtain ⟨b,hb⟩ := hq k
    refine ⟨E y b,?_,?_⟩
    · rw [hH,←openingFoldRepresentation_range]
      exact ⟨b,rfl⟩
    · rw [hb,map_mul,map_mul,map_inv]
      rfl
  obtain ⟨a,ha,hLabels⟩ := hconj h₁ h₂
  rw [hG,hH] at ha
  rw [hH] at hLabels
  obtain ⟨hxy,hpq⟩ := physical_codes_equal hN x y i.1.property j.1.property i.2 j.2 hd a ha hLabels
  exact Prod.ext (congrArg Subtype.val hxy) hpq

/-- The entire family of labelled strict cells stays disjoint
after forgetting the reference marking on the opened sphere. -/
theorem positive_opening_unmarked_injective (hN : 2 ≤ N)
    (chart : ∀ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i →
      BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) r))
    (hg : ∀ i y, PositiveDegreeOneOpeningGeometry J hr i y
      (J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hr.le)
        (BorderedWP.forgetMarking _ _ (chart i y)))) :
    Function.Injective (fun z : Σ i, ActualFiniteWPStrictShapeCell (N := N) i =>
      BorderedWP.forgetMarking _ _ (chart z.1 z.2)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  apply (strict_opening_code_embedding N).injective
  change BorderedWP.forgetMarking _ _ (chart i x) =
    BorderedWP.forgetMarking _ _ (chart j y) at h
  have hx := hg i x
  rw [h] at hx
  exact positive_opening_recovers_labels J hr hN i j x y hx (hg j y)

/-- Only the actual forward twist contractions remain in the general
positive mixture identity. All marking and global separation properties
of the physical cells are proved here. -/
theorem opening_mixture_from_twist_contractions (hN : 2 ≤ N) :
    ∃ chart : ∀ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i →
      BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) r),
      (∀ i, Continuous (chart i)) ∧ (∀ i, Function.Injective (chart i)) ∧
      (∀ i y, PositiveDegreeOneOpeningGeometry J hr i y
        (J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hr.le)
          (BorderedWP.forgetMarking _ _ (chart i y)))) ∧
      Function.Injective (fun z : Σ i, ActualFiniteWPStrictShapeCell (N := N) i =>
        BorderedWP.forgetMarking _ _ (chart z.1 z.2)) ∧
      ((∀ i, OpeningForwardTwists
        (J.family.coordinates _ (oneBoundaryLengths_nonneg (N + 2) r hr.le)) i (chart i)) →
      let D := actualFiniteWPDictionary W
      let l := oneBoundaryLengths (N + 2) r
      let p := cuspVolume G 0 (N + 2) / wpVolume G 0 (N + 2) l
      ∃ decode : FiniteTree × Equiv.Perm (Fin N) → G.Moduli 0 (N + 2) l,
        Measurable decode ∧ Measurable (decode ∘ D.encode) ∧
        (∀ i y, PositiveDegreeOneOpeningGeometry J hr i y
          (decode (actualFiniteWPLabelledShapeCode i y))) ∧
        0 ≤ 1 - p ∧ 1 - p ≤ r ^ 2 / 16 ∧
        ∃ R : Measure (G.Moduli 0 (N + 2) l), IsProbabilityMeasure R ∧
          oneBoundaryWPProbability G (N + 2) r =
            ENNReal.ofReal p • Measure.map (decode ∘ D.encode) (wpProbability G 0 (N + 2)) +
              ENNReal.ofReal (1 - p) • R) := by
  obtain ⟨chart,hc',hi,hg,hfinal⟩ := opening_mixture_of_unmarked_recovery J hr hN
  have h := positive_opening_unmarked_injective J hr hN chart hg
  exact ⟨chart,hc',hi,hg,h,hfinal h⟩

end WP.V5.CuspOpening
