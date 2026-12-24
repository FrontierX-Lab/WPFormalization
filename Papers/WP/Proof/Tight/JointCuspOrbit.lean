import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.Tight.JointCuspDefect
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveSingletonIntegral
import Papers.WP.Proof.Marked.ExternalBoundaryPermutation
import Papers.WP.Proof.Volumes.BoundaryPolynomial
/-! The one-cusp correction kernel from an ordinary physical orbit.
The input to the unfolding is the labelled pair of pants consisting of
one inherited boundary, one distinguished cusp and the new cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspOrbit

open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

variable (g : ℕ) {p : ℕ} (i : Fin p)

abbrev cut : MulticurveCutData (p + 1) 1 where
  components := 2
  genus := fun c => if c = 0 then 0 else g
  cuspVertex := fun j => if j ∈ ({i.castSucc, Fin.last p} : Finset (Fin (p + 1))) then 0 else 1
  edgeVertex := fun e => e.2

local notation "D" => cut g i

lemma connected : (D).ConnectedWithin Finset.univ := by
  refine ⟨Finset.univ_nonempty, ?_⟩
  intro a ha b hb
  by_cases h : a = b
  · subst b
    exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    refine ⟨ha, hb, 0, ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [cut]

lemma euler : (∑ c, (D).genus c) + 1 + 1 = g + (D).components := by
  change (∑ c : Fin 2, if c = 0 then 0 else g) + 1 + 1 = g + 2
  simp [Fin.sum_univ_two, Nat.add_assoc]

lemma orientation : (D).orientationStabilizerIndex = 1 := by
  have hz : (D).cuspVertex (Fin.last p) = 0 := by simp [cut]
  let b : {f : Fin 1 → Bool // (D).FlipPreserves f} :=
    ⟨fun _ => false, Equiv.refl _, by simp, by simp, by simp⟩
  classical
  rw [MulticurveCutData.orientationStabilizerIndex, Nat.card_eq_fintype_card]
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨b, ?_⟩
  rintro ⟨f, v, _, hv, he⟩
  apply Subtype.ext
  funext j
  change f j = false
  have h := hv (Fin.last p)
  rw [hz] at h
  have e := he j 0
  change v 0 = if f j then (0 : Fin 2).rev else 0 at e
  rw [h] at e
  cases hf : f j
  · rfl
  · rw [hf] at e
    exact ((show (0 : Fin 2) ≠ (0 : Fin 2).rev by decide) e).elim

def edge (c : Fin 2) : {e : Fin 1 × Fin 2 // (D).edgeVertex e = c} := ⟨(0, c), rfl⟩

lemma edge_unique (c : Fin 2) (j : {e : Fin 1 × Fin 2 // (D).edgeVertex e = c}) :
    j = edge g i c := by
  apply Subtype.ext
  exact Prod.ext (Subsingleton.elim _ _) j.property

lemma pants_count : (D).boundaryCount 0 = 3 := by
  let S : Finset (Fin (p + 1)) := {i.castSucc, Fin.last p}
  have he (j : Fin (p + 1)) : (D).cuspVertex j = 0 ↔ j ∈ S := by
    change (if j ∈ S then (0 : Fin 2) else 1) = 0 ↔ j ∈ S
    by_cases hj : j ∈ S <;> simp [hj]
  have hc : Fintype.card {j : Fin (p + 1) // (D).cuspVertex j = 0} = 2 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight he)]
    rw [Fintype.card_coe]
    simp [S]
  have h1 : Fintype.card {e : Fin 1 × Fin 2 // (D).edgeVertex e = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨edge g i 0, edge_unique g i 0⟩
  unfold MulticurveCutData.boundaryCount MulticurveCutData.Boundary
  rw [Fintype.card_sum, hc, h1]

lemma survivor (j : Fin p) (hj : j ≠ i) : (D).cuspVertex j.castSucc = 1 := by
  simp [cut, hj]

def inherited (j : Fin p) : (D).Boundary 1 :=
  if h : j = i then Sum.inr (edge g i 1) else Sum.inl ⟨j.castSucc, survivor g i j h⟩

lemma inherited_bijective : Bijective (inherited g i) := by
  constructor
  · intro a b h
    by_cases ha : a = i
    · by_cases hb : b = i
      · rw [ha, hb]
      · simp [inherited, ha, hb] at h
    · by_cases hb : b = i
      · simp [inherited, ha, hb] at h
      · simp only [inherited, dite_eq_right ha, dite_eq_right hb] at h
        exact Fin.castSucc_injective p (congrArg Subtype.val (Sum.inl.inj h))
  · rintro (⟨j, hj⟩ | e)
    · induction j using Fin.lastCases with
      | last => simp [cut] at hj
      | cast j =>
        have h : j ≠ i := by
          intro he
          subst j
          simp [cut] at hj
        exact ⟨j, by simp [inherited, h]⟩
    · refine ⟨i, ?_⟩
      simp [inherited, edge_unique g i 1 e]

def order : Fin p ≃ Fin ((D).boundaryCount 1) :=
  (Equiv.ofBijective _ (inherited_bijective g i)).trans (Fintype.equivFin ((D).Boundary 1))

lemma outer_count : (D).boundaryCount 1 = p := by
  simpa using Fintype.card_congr (order g i).symm

lemma stable (hs : Stable g p) : ∀ c, Stable ((D).genus c) ((D).boundaryCount c) := by
  intro c
  fin_cases c
  · change Stable 0 ((D).boundaryCount 0)
    rw [pants_count]
    decide
  · change Stable g ((D).boundaryCount 1)
    rw [outer_count]
    exact hs

lemma inherited_lengths (L : Fin p → ℝ) (x : Fin 1 → ℝ) :
    inheritedCutLengths (D) 1 (Fin.append L (fun _ : Fin 1 => 0)) x ∘ order g i =
      Function.update L i (x 0) := by
  funext j
  have ho : order g i j = Fintype.equivFin ((D).Boundary 1) (inherited g i j) := rfl
  rw [comp_apply, ho, inheritedCutLengths, Equiv.symm_apply_apply]
  by_cases h : j = i
  · subst j
    simp [inherited, edge]
  · simp only [inherited, dite_eq_right h, Sum.elim_inl, Function.update_of_ne h]
    exact Fin.append_left L (fun _ : Fin 1 => 0) j

lemma inherited_nonneg (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j) (x : PositiveLengths 1)
    (c : Fin 2) :
    ∀ j, 0 ≤ inheritedCutLengths (D) c (Fin.append L (fun _ : Fin 1 => 0)) x.val j := by
  have h (j : Fin (p + 1)) : 0 ≤ Fin.append L (fun _ : Fin 1 => 0) j := by
    refine Fin.addCases (m := p) (n := 1) ?_ ?_ j
    · intro a
      rw [Fin.append_left]
      exact hL a
    · intro a
      rw [Fin.append_right]
  intro j
  unfold inheritedCutLengths
  cases (Fintype.equivFin ((D).Boundary c)).symm j with
  | inl a => exact h a.val
  | inr a => exact (x.property a.val.1).le

lemma pants_cusp (P : PsiTheory) : volumeModel P 0 3 = 1 := by
  change mixedBracket P 0 [0, 0, 0] = 1
  rw [mixedBracket_eq_scaled_normalized_zero]
  have hn := (initial_amplitudes P 0 ⟨le_rfl, y₀_pos.le⟩).1
  norm_num [dimension, hn]

lemma pants_volume (P : PsiTheory) (L : Fin 3 → ℝ) :
    boundaryVolumeModel P 0 3 L = 1 := by
  have he : degreeTuples 0 3 = {0} := by
    ext b
    rw [mem_degreeTuples_iff, Finset.mem_singleton]
    constructor
    · intro hb
      funext j
      exact Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun i _ => Nat.zero_le (b i)) (Finset.mem_univ j)).trans hb)
    · rintro rfl
      simp
  rw [boundaryVolumeModel, he, Finset.sum_singleton]
  have ho : List.ofFn (0 : Fin 3 → ℕ) = List.replicate 3 0 := List.ofFn_const 3 0
  simpa [ho, volumeModel] using pants_cusp P

universe u v w
variable {Ψ : PsiTheory} (G : WeilPeterssonGeometry.{u, v} Ψ)

lemma product_scalar (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j)
    (x : PositiveLengths 1) :
    (Measure.pi fun c => G.wpMeasure ((D).genus c) ((D).boundaryCount c)
      (inheritedCutLengths (D) c (Fin.append L (fun _ : Fin 1 => 0)) x.val)) univ *
        ENNReal.ofReal (x.val 0) =
      ENNReal.ofReal (x.val 0 * boundaryVolumeModel Ψ g p (Function.update L i (x.val 0))) := by
  let A (c : Fin 2) := inheritedCutLengths (D) c (Fin.append L (fun _ : Fin 1 => 0)) x.val
  let μ (c : Fin 2) := G.wpMeasure ((D).genus c) ((D).boundaryCount c) (A c)
  have hN := inherited_nonneg g i L hL x
  have hf (c : Fin 2) := G.finite_volume _ _ (A c) (stable g i hs c) (hN c)
  let _ (c : Fin 2) : IsFiniteMeasure (μ c) := ⟨lt_top_iff_ne_top.mpr (hf c)⟩
  have hm (c : Fin 2) : μ c univ =
      ENNReal.ofReal (boundaryVolumeModel Ψ ((D).genus c) ((D).boundaryCount c) (A c)) := by
    rw [← Geometry.wpVolume_eq_boundaryVolumeModel Ψ G _ _ _ (stable g i hs c) (hN c),
      wpVolume, ENNReal.ofReal_toReal (hf c)]
  have hp (n : ℕ) (hn : n = 3) (M : Fin n → ℝ) : boundaryVolumeModel Ψ 0 n M = 1 := by
    subst n
    exact pants_volume Ψ M
  have h0 : μ 0 univ = 1 := by
    rw [hm]
    change ENNReal.ofReal (boundaryVolumeModel Ψ 0 _ _) = _
    rw [hp _ (pants_count g i), ENNReal.ofReal_one]
  have h1 : μ 1 univ =
      ENNReal.ofReal (boundaryVolumeModel Ψ g p (Function.update L i (x.val 0))) := by
    rw [hm, ← inherited_lengths g i L x.val, boundaryVolumeModel_reindex]
    rfl
  change (Measure.pi μ) univ * _ = _
  rw [Measure.pi_univ, Fin.prod_univ_two, h0, one_mul, h1, mul_comm,
    ENNReal.ofReal_mul (x.property 0).le]

def corrected (P : PsiTheory) (L : Fin p → ℝ) (t : ℝ) : ℝ :=
  t * boundaryVolumeModel P g p (Function.update L i t)

lemma continuous_corrected (P : PsiTheory) (L : Fin p → ℝ) :
    Continuous (corrected g i P L) := by
  have h (j : Fin p) : Continuous fun t => Function.update L i t j := by
    by_cases he : j = i
    · subst j
      simp only [Function.update_self]
      exact continuous_id
    · simp only [Function.update_of_ne he]
      exact continuous_const
  unfold corrected boundaryVolumeModel
  apply Continuous.mul continuous_id
  apply continuous_finsetSum
  intro d _
  apply Continuous.mul continuous_const
  apply continuous_finsetProd
  intro j _
  exact ((h j).pow _).div_const _

include G in
lemma corrected_nonneg (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ corrected g i Ψ L t := by
  have h (j : Fin p) : 0 ≤ Function.update L i t j := by
    by_cases he : j = i
    · subst j
      rwa [Function.update_self]
    · rw [Function.update_of_ne he]
      exact hL j
  rw [corrected, ← Geometry.wpVolume_eq_boundaryVolumeModel Ψ G _ _ _ hs h]
  exact mul_nonneg ht ENNReal.toReal_nonneg

def kernel (P : PsiTheory) (L : Fin p → ℝ) : ℝ := ∫ t in 0..L i, corrected g i P L t

include G in
lemma kernel_nonneg (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j) :
    0 ≤ kernel g i Ψ L :=
  intervalIntegral.integral_nonneg (hL i) (fun t ht => corrected_nonneg g i G hs L hL t ht.1)

def test (L : Fin p → ℝ) : ℝ → ℝ≥0∞ := (Iic (L i)).indicator fun _ => 1

lemma measurable_test (L : Fin p → ℝ) : Measurable (test i L) :=
  measurable_const.indicator measurableSet_Iic

include G in
lemma singleton_integral (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j) :
    (∫⁻ x : PositiveLengths 1, test i L (x.val 0) *
        ((Measure.pi fun c => G.wpMeasure ((D).genus c) ((D).boundaryCount c)
          (inheritedCutLengths (D) c (Fin.append L (fun _ : Fin 1 => 0)) x.val)) univ *
          ENNReal.ofReal (x.val 0)) ∂positiveLengthMeasure) =
        ENNReal.ofReal (kernel g i Ψ L) := by
  let K := corrected g i Ψ L
  let T (t : ℝ) := test i L t * ENNReal.ofReal (K t)
  let U := {x : Fin 1 → ℝ | ∀ j, 0 < x j}
  have hu : U = {x : Fin 1 → ℝ | 0 < x 0} := by
    ext x
    exact ⟨fun h => h 0, fun h j => by rw [Subsingleton.elim j 0]; exact h⟩
  have hU : MeasurableSet U := by
    rw [hu]
    exact measurableSet_lt measurable_const (measurable_pi_apply 0)
  have he : T = (Iic (L i)).indicator (fun t => ENNReal.ofReal (K t)) := by
    funext t
    by_cases ht : t ∈ Iic (L i) <;> simp [T, test, ht]
  calc
    _ = ∫⁻ x : PositiveLengths 1, T (x.val 0) ∂positiveLengthMeasure := by
      apply lintegral_congr
      intro x
      exact congrArg (fun v => test i L (x.val 0) * v) (product_scalar g i G hs L hL x)
    _ = ∫⁻ x : Fin 1 → ℝ in U, T (x 0) := lintegral_subtype_comap hU (fun x => T (x 0))
    _ = ∫⁻ t in Ioi (0 : ℝ), T t := by
      let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
      have h :=
        (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm.setLIntegral_comp_preimage_emb
          e.symm.measurableEmbedding (fun x : Fin 1 → ℝ => T (x 0)) U
      rw [hu] at h ⊢
      exact h.symm
    _ = _ := by
      rw [he, setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic,
        kernel, intervalIntegral.integral_of_le (hL i)]
      symm
      apply ofReal_integral_eq_lintegral_ofReal
      · exact ((continuous_corrected g i Ψ L).intervalIntegrable 0 (L i)).1
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact corrected_nonneg g i G hs L hL t ht.1.le

lemma extended_nonneg (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j) :
    ∀ j, 0 ≤ Fin.append L (fun _ : Fin 1 => 0) j := by
  intro j
  refine Fin.addCases (m := p) (n := 1) ?_ ?_ j
  · intro a
    rw [Fin.append_left]
    exact hL a
  · intro a
    rw [Fin.append_right]

lemma with_cusp_stable (hs : Stable g p) : Stable g (p + 1) := by
  unfold Stable at *
  omega

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift

section Orbit

variable {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
  {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc}
  (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)

def ReadsOrbit (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j)
    (f : G.Moduli g (p + 1) (Fin.append L (fun _ : Fin 1 => 0)) → ℝ≥0∞) : Prop :=
  let hg := with_cusp_stable g hs
  let S := W₀.typeData g (p + 1) hg
  let R := S.reference
  let P := S.referencePeripheral
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let A := Fin.append L (fun _ : Fin 1 => 0)
  let e := (Slices.typeSource g (p + 1) hg).toOriginal A (extended_nonneg L hL)
  ∃ (E : ReferencePants R P g) (j : Fin 1 ↪ Fin (pantsDimension g (p + 1))),
    (let κ := (actualReferencePantsCut R l P E).classes ∘ j
     let F := actualReferencePantsCut R l P E
     Nonempty ((cutData l.group κ (F.injective.comp j.injective)
       (fun a => F.simple (j a)) (fun a b h => F.disjoint (j a) (j b) (j.injective.ne h))
       (actual_reference_native_finite_area R l)
       (peripheralCuspClassEquiv R.val l P)).Isomorphism (D))) ∧
    f = referenceOrbitLengthTest S.markingGroup (E.axis (j 0)).deck (test i L) ∘ e.symm


theorem orbit_of_fibre (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j)
    (b : LengthFace (p + 1) {j | Fin.append L (fun _ : Fin 1 => 0) j = 0})
    (hb : b.val = Fin.append L (fun _ : Fin 1 => 0))
    (l : SL2Lift (Deck (W₀.typeData g _ (with_cusp_stable g hs)).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hl : l = classicalLift (Deck (W₀.typeData g _ (with_cusp_stable g hs)).reference.val)
      (W₀.typeData g _ (with_cusp_stable g hs)).reference.val.property.2)
    (hu :
      let hg := with_cusp_stable g hs
      let S := W₀.typeData g (p + 1) hg
      let R := S.reference
      let P := S.referencePeripheral
      let ν := (Slices.typeSource g _ hg).family.measure b.val b.nonnegative
      ∃ (E : ReferencePants R P g) (j : Fin 1 ↪ Fin (pantsDimension g (p + 1))),
        (let κ := (actualReferencePantsCut R l P E).classes ∘ j
         let F := actualReferencePantsCut R l P E
         Nonempty ((cutData l.group κ (F.injective.comp j.injective)
           (fun a => F.simple (j a)) (fun a b h => F.disjoint (j a) (j b) (j.injective.ne h))
           (actual_reference_native_finite_area R l)
           (peripheralCuspClassEquiv R.val l P)).Isomorphism (D))) ∧
        ∀ f : ℝ → ℝ≥0∞, Measurable f →
          let T := referenceOrbitLengthTest (L := b.val) S.markingGroup (E.axis (j 0)).deck f
          Measurable T ∧
          ((D).orientationStabilizerIndex : ℝ≥0∞) * (∫⁻ z, T z ∂ν) =
            ∫⁻ x : PositiveLengths 1, f (x.val 0) *
              ((Measure.pi fun c => G.wpMeasure ((D).genus c) ((D).boundaryCount c)
                (inheritedCutLengths (D) c b.val x.val)) univ * ENNReal.ofReal (x.val 0))
                ∂positiveLengthMeasure) :
    ∃ f : G.Moduli g (p + 1) (Fin.append L (fun _ : Fin 1 => 0)) → ℝ≥0∞,
      ReadsOrbit g i W₀ Slices hs L hL f ∧ Measurable f ∧
      (∫⁻ X, f X ∂G.wpMeasure g (p + 1) (Fin.append L (fun _ : Fin 1 => 0))) =
        ENNReal.ofReal (kernel g i Ψ L) := by
  subst l
  rcases b with ⟨A, hA⟩
  change A = _ at hb
  subst A
  let hg := with_cusp_stable g hs
  let S := W₀.typeData g (p + 1) hg
  let A := Fin.append L (fun _ : Fin 1 => 0)
  let e := (Slices.typeSource g _ hg).toOriginal A (extended_nonneg L hL)
  obtain ⟨E, j, hcut, hint⟩ := hu
  let T := referenceOrbitLengthTest (L := A) S.markingGroup (E.axis (j 0)).deck (test i L)
  obtain ⟨hT, ht⟩ := hint (test i L) (measurable_test i L)
  refine ⟨T ∘ e.symm, ⟨E, j, hcut, rfl⟩, hT.comp e.symm.measurable, ?_⟩
  have hmp := (Slices.typeSource g _ hg).measure_preserving A (extended_nonneg L hL)
  have he := (MeasurePreserving.symm e hmp).lintegral_comp hT
  rw [orientation, Nat.cast_one, one_mul] at ht
  exact he.trans (ht.trans (singleton_integral g i G hs L hL))

end Orbit

open TightMoments CuspDefect
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

theorem obstruction_one_iff (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j) :
    ObstructionIntegral g p 0 L ↔
      defect g (p + 1) (Fin.append L (fun _ : Fin 1 => 0)) p =
        ∑ i, kernel g i jointTheory L := by
  simp only [ObstructionIntegral, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one,
    Nat.zero_add, pants_cusp, one_mul, Nat.sub_zero, joint_unfilled_volume]
  apply iff_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [kernel, intervalIntegral.integral_of_le (hL j), intervalIntegral.integral_of_le (hL j)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have h (r : Fin p) : 0 ≤ Function.update L j t r := by
    by_cases he : r = j
    · subst r
      rw [Function.update_self]
      exact ht.1.le
    · rw [Function.update_of_ne he]
      exact hL r
  exact congrArg (t * ·) (Geometry.wpVolume_eq_boundaryVolumeModel jointTheory jointGeometry
    g p _ hs h)

def CountRule (g : ℕ) (L : Fin p → ℝ)
    (f : Fin p → actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞) : Prop :=
  let A := Fin.append L (fun _ : Fin 1 => 0)
  ∀ᵐ X ∂actualWPModuliMeasure g (p + 1) A,
    (∑ i, f i X) = (obstruction g (p + 1) A p).indicator (fun _ => (1 : ℝ≥0∞)) X

theorem integral_of_counts (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j)
    (f : Fin p → actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hu : ∀ i, (∫⁻ X, f i X ∂actualWPModuliMeasure g (p + 1)
      (Fin.append L (fun _ => 0))) = ENNReal.ofReal (kernel g i jointTheory L))
    (hc : CountRule g L f) :
    ObstructionIntegral g p 0 L := by
  apply (obstruction_one_iff g hs L hL).mpr
  have he := lintegral_congr_ae hc
  rw [lintegral_finsetSum _ (fun i _ => hf i),
    lintegral_indicator (measurable_obstruction _ _ _ _), setLIntegral_one] at he
  simp only [hu] at he
  rw [defect, ← he, ← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    kernel_nonneg g j jointGeometry hs L hL)]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg (fun j _ =>
    kernel_nonneg g j jointGeometry hs L hL))

open WP.V5.GenuineChildCut
local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

def JointFamily (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j)
    (f : Fin p → actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞) : Prop :=
  ∃ Slices : ClassicalBorderedSlices W₀, ∀ i, ReadsOrbit g i W₀ Slices hs L hL (f i)

lemma simultaneous (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j)
    (Slices : ClassicalBorderedSlices W₀)
    (h : ∀ i : Fin p, ∃ f : actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞,
      ReadsOrbit g i W₀ Slices hs L hL f ∧ Measurable f ∧
      (∫⁻ X, f X ∂actualWPModuliMeasure g (p + 1) (Fin.append L (fun _ => 0))) =
        ENNReal.ofReal (kernel g i jointTheory L)) :
    ∃ f : Fin p → actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞,
      JointFamily g hs L hL f ∧ (∀ i, Measurable (f i)) ∧
      (∀ i, (∫⁻ X, f i X ∂actualWPModuliMeasure g (p + 1) (Fin.append L (fun _ => 0))) =
        ENNReal.ofReal (kernel g i jointTheory L)) ∧
      (CountRule g L f → ObstructionIntegral g p 0 L) := by
  choose f hf hm hu using h
  exact ⟨f, ⟨Slices, hf⟩, hm, hu, integral_of_counts g hs L hL f hm hu⟩

/-- Unconditional assembly on the original jointly measured WP family.
Each summand is the count of a specified reference orbit. Identifying
their sum with the actual obstruction indicator is the remaining step. -/
theorem joint_orbits (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j) :
    ∃ f : Fin p → actualWPModuli g (p + 1) (Fin.append L (fun _ => 0)) → ℝ≥0∞,
      JointFamily g hs L hL f ∧ (∀ i, Measurable (f i)) ∧
      (∀ i, (∫⁻ X, f i X ∂actualWPModuliMeasure g (p + 1) (Fin.append L (fun _ => 0))) =
        ENNReal.ofReal (kernel g i jointTheory L)) ∧
      (CountRule g L f → ObstructionIntegral g p 0 L) := by
  obtain ⟨Slices, _⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  refine simultaneous g hs L hL Slices ?_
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
    (exists_positive_singleton_orbit_integral W₀ Slices (cut g i) (stable g i hs) hg
      (connected g i) (euler g i) l b)

end WP.V5.GenuineChildCut.CuspOrbit

end
