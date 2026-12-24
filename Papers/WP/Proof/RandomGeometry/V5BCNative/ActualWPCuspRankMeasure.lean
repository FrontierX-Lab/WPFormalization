import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteCuspRankMatrix
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualWPCuspUnitPairDictionary
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualWPCuspRowExchangeability

/-! The finite WP chart identifies the mean measures of all physical cusp
pairs and of the distinguished origin row with the strict finite tree
readout. The finite means eliminate the pointwise choice of cusp enumeration. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.External WP.External.HyperbolicPacking

private theorem labelMap_last (N : ℕ) (p : Equiv.Perm (Fin N)) :
    labelMap N p (Fin.last (N+1)) = Fin.last (N+1) := by
  apply Fin.ext
  simp [labelMap,Fin.val_last]

private theorem rank_matrix_cast (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (m n : ℕ) (h : m = n) (i j : Fin (m+2)) :
    actualFiniteCuspRankMatrix F m t i j =
      actualFiniteCuspRankMatrix F n t (Fin.cast (congrArg (fun k => k+2) h) i)
        (Fin.cast (congrArg (fun k => k+2) h) j) := by
  subst n
  rfl

private theorem labelMap_leftInverse (N : ℕ) (p : Equiv.Perm (Fin N)) :
    Function.LeftInverse (labelMap N p.symm) (labelMap N p) := by
  intro j
  by_cases h0 : j.val = 0
  · have hJ : j = 0 := Fin.ext h0
    simp [hJ,labelMap]
  by_cases hlast : j.val = N+1
  · have hJ : j = Fin.last (N+1) := Fin.ext hlast
    simp only [hJ,labelMap_last]
  let k : Fin N := ⟨j.val-1,by have := j.isLt; omega⟩
  have hk : k.val+1 = j.val := by dsimp [k]; omega
  have h : (p k).val < N := (p k).isLt
  have hFirst : labelMap N p j = ⟨(p k).val+1,by omega⟩ := by
    simp only [labelMap,h0,hlast,dite_false]
    rfl
  rw [hFirst]
  have hBack : (⟨(p k).val+1-1,by omega⟩ : Fin N) = p k := Fin.ext (Nat.add_sub_cancel _ _)
  simp only [labelMap,Nat.succ_ne_zero,dite_false,
    show (p k).val+1 ≠ N+1 by omega,hBack,Equiv.symm_apply_apply]
  exact Fin.ext hk

private def finiteLabelPermutation (N : ℕ) (p : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N+2)) :=
  Equiv.ofBijective (labelMap N p) (Finite.injective_iff_bijective.mp (labelMap_leftInverse N p).injective)

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N+2)}
  {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}

/-- One pointwise permutation fixes the original distinguished origin and
simultaneously identifies every entry of the Borel rank matrix with
the actual labelled WP distance. -/
theorem actual_wp_unit_proxy_eq_rank_matrix_ae
    (D : ClassicalFiniteWPDictionary B N hs W F) (hN : 2 ≤ N) :
    ∀ᵐ X ∂wpProbability G 0 (N+2),
      ∃ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
      ∃ e : Equiv.Perm (Fin (N+2)), e (Fin.last (N+1)) = Fin.last (N+1) ∧
        ∀ i j, liftedLabelledUnitProxyDistance (W.sourceCusps X) i j =
          actualFiniteCuspRankMatrix F N ⟨(D.encode X).1,ht⟩ (e i) (e j) := by
  filter_upwards [actual_wp_unit_proxy_matches_finite_dictionary_ae D] with X hX
  obtain ⟨ht,hSize,hX⟩ := hX
  let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
  have htN : 2 ≤ t.val.1.numLeaves := hSize.symm ▸ hN
  obtain ⟨e,he,hE⟩ := actualFiniteCuspRankMatrix_eq_physical F t htN
  let L := finiteLabelPermutation N (D.encode X).2
  have hL : L (Fin.last (N+1)) = Fin.last (N+1) := labelMap_last N _
  let c := finCongr (congrArg (fun n => n+2) hSize.symm)
  let E := ((L.trans c).trans e.symm).trans c.symm
  have hC : c (Fin.last (N+1)) = Fin.last (t.val.1.numLeaves+1) := by
    apply Fin.ext
    exact congrArg (fun n => n+1) hSize.symm
  have hCE (i : Fin (N+2)) : c (E i) = e.symm (c (L i)) := c.apply_symm_apply _
  refine ⟨ht,E,?_,?_⟩
  · apply c.injective
    rw [hCE,hL,hC]
    apply e.injective
    rw [e.apply_symm_apply,he]
  · intro i j
    have hD := hX i j
    have hMatch : liftedLabelledUnitProxyDistance (W.sourceCusps X) i j =
        liftedLabelledUnitProxyDistance (F.realize t).cusps (c (L i)) (c (L j)) := hD
    rw [hMatch,rank_matrix_cast F t N t.val.1.numLeaves hSize.symm]
    change _ = actualFiniteCuspRankMatrix F t.val.1.numLeaves t (c (E i)) (c (E j))
    simp only [hCE,hE,Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem measurable_rank_entry (F : ClassicalFiniteGeometrySource) (N : ℕ)
    (i j : Fin (N+2)) :
    Measurable (fun t : StrictFiniteTree 0 => actualFiniteCuspRankMatrix F N t i j) := by
  let C (z : StrictFiniteTree 0×(Fin (N+2)×Fin (N+2))) :=
    actualFiniteCuspRankMatrix F N z.1 z.2.1 z.2.2
  let r (t : StrictFiniteTree 0) := (t,(i,j))
  have hC : Measurable C := measurable_actualFiniteCuspRankMatrix F N
  have hr : Measurable r := measurable_id.prodMk measurable_const
  change Measurable (C ∘ r)
  exact hC.comp hr

private theorem actual_wp_origin_row_sum_aemeasurable
    (D : ClassicalFiniteWPDictionary B N hs W F) (hN : 2 ≤ N)
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    AEMeasurable (fun X =>
      ∑ j, φ (liftedLabelledUnitProxyDistance (W.sourceCusps X) (Fin.last (N+1)) j))
      (wpProbability G 0 (N+2)) := by
  classical
  let g (t : StrictFiniteTree 0) := ∑ j, φ (actualFiniteCuspRankMatrix F N t (Fin.last (N+1)) j)
  have hg : Measurable g := Finset.measurable_sum _ fun j _ => hφ.comp (measurable_rank_entry F N _ j)
  let g₀ (t : FiniteTree) := if h : StrictAdmissible 0 t.1 t.2 then g ⟨t,h⟩ else 0
  have hg₀ : Measurable g₀ := Measurable.dite hg measurable_const (SourceConstruction.measurableSet_finiteStrict 0)
  refine ((hg₀.comp (measurable_fst.comp D.measurable_encode)).aemeasurable).congr ?_
  filter_upwards [actual_wp_unit_proxy_eq_rank_matrix_ae D hN] with X hX
  obtain ⟨ht,e,he,hE⟩ := hX
  dsimp only [g₀,Function.comp_apply]
  rw [dite_eq_left ht]
  simp_rw [hE,he]
  exact (Equiv.sum_comp e (fun j => φ (actualFiniteCuspRankMatrix F N ⟨(D.encode X).1,ht⟩
    (Fin.last (N+1)) j))).symm

/-- The exact origin row expectation under the same normalized WP law
and the strict finite tree law, for every measurable nonnegative test. -/
theorem actual_wp_origin_row_sum_lintegral_eq_strict_tree
    (D : ClassicalFiniteWPDictionary B N hs W F) (hN : 2 ≤ N)
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ X, ∑ j, φ (liftedLabelledUnitProxyDistance (W.sourceCusps X) (Fin.last (N+1)) j)
      ∂wpProbability G 0 (N+2) =
    ∫⁻ t, ∑ j, φ (actualFiniteCuspRankMatrix F N t (Fin.last (N+1)) j)
      ∂strictFiniteBCTreeLaw N := by
  classical
  let g (t : StrictFiniteTree 0) := ∑ j, φ (actualFiniteCuspRankMatrix F N t (Fin.last (N+1)) j)
  have hg : Measurable g := Finset.measurable_sum _ fun j _ => hφ.comp (measurable_rank_entry F N _ j)
  let g₀ (t : FiniteTree) := if h : StrictAdmissible 0 t.1 t.2 then g ⟨t,h⟩ else 0
  have hg₀ : Measurable g₀ := Measurable.dite hg measurable_const (SourceConstruction.measurableSet_finiteStrict 0)
  have hm : Measurable (fun X => (D.encode X).1) := measurable_fst.comp D.measurable_encode
  have hA :
      (fun X => ∑ j, φ (liftedLabelledUnitProxyDistance (W.sourceCusps X) (Fin.last (N+1)) j))
        =ᵐ[wpProbability G 0 (N+2)] (fun X => g₀ (D.encode X).1) := by
    filter_upwards [actual_wp_unit_proxy_eq_rank_matrix_ae D hN] with X hX
    obtain ⟨ht,e,he,hE⟩ := hX
    dsimp only [g₀]
    rw [dite_eq_left ht]
    simp_rw [hE,he]
    exact Equiv.sum_comp e (fun j =>
      φ (actualFiniteCuspRankMatrix F N ⟨(D.encode X).1,ht⟩ (Fin.last (N+1)) j))
  calc
    _ = ∫⁻ X, g₀ (D.encode X).1 ∂wpProbability G 0 (N+2) := lintegral_congr_ae hA
    _ = ∫⁻ t, g₀ t ∂fixedSizeTreeMeasure 0 N := by rw [←lintegral_map hg₀ hm,D.normalized_tree_law]
    _ = ∫⁻ t, g t ∂strictFiniteBCTreeLaw N := by
      rw [←strictFiniteBCTreeLaw_map_val N (by omega),lintegral_map hg₀ measurable_subtype_coe]
      apply lintegral_congr
      intro t
      exact dite_eq_left t.property

/-- The exact all-pairs expectation under the same normalized WP law
and the strict finite tree law, for every measurable nonnegative test. -/
theorem actual_wp_pair_sum_lintegral_eq_strict_tree
    (D : ClassicalFiniteWPDictionary B N hs W F) (hN : 2 ≤ N)
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ X, ∑ i, ∑ j, φ (liftedLabelledUnitProxyDistance (W.sourceCusps X) i j)
      ∂wpProbability G 0 (N+2) =
    ∫⁻ t, ∑ i, ∑ j, φ (actualFiniteCuspRankMatrix F N t i j)
      ∂strictFiniteBCTreeLaw N := by
  classical
  let g (t : StrictFiniteTree 0) := ∑ i, ∑ j, φ (actualFiniteCuspRankMatrix F N t i j)
  have hg : Measurable g := Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => hφ.comp (measurable_rank_entry F N i j)
  let g₀ (t : FiniteTree) := if h : StrictAdmissible 0 t.1 t.2 then g ⟨t,h⟩ else 0
  have hg₀ : Measurable g₀ := Measurable.dite hg measurable_const (SourceConstruction.measurableSet_finiteStrict 0)
  have hm : Measurable (fun X => (D.encode X).1) := measurable_fst.comp D.measurable_encode
  have hA :
      (fun X => ∑ i, ∑ j, φ (liftedLabelledUnitProxyDistance (W.sourceCusps X) i j))
        =ᵐ[wpProbability G 0 (N+2)] (fun X => g₀ (D.encode X).1) := by
    filter_upwards [actual_wp_unit_proxy_eq_rank_matrix_ae D hN] with X hX
    obtain ⟨ht,e,_,hE⟩ := hX
    dsimp only [g₀]
    rw [dite_eq_left ht]
    simp_rw [hE]
    calc
      _ = ∑ i, ∑ j, φ (actualFiniteCuspRankMatrix F N ⟨(D.encode X).1,ht⟩ (e i) j) :=
        Finset.sum_congr rfl (fun i _ => Equiv.sum_comp e (fun j =>
          φ (actualFiniteCuspRankMatrix F N ⟨(D.encode X).1,ht⟩ (e i) j)))
      _ = g _ := Equiv.sum_comp e (fun i => ∑ j,
        φ (actualFiniteCuspRankMatrix F N ⟨(D.encode X).1,ht⟩ i j))
  calc
    _ = ∫⁻ X, g₀ (D.encode X).1 ∂wpProbability G 0 (N+2) := lintegral_congr_ae hA
    _ = ∫⁻ t, g₀ t ∂fixedSizeTreeMeasure 0 N := by rw [←lintegral_map hg₀ hm,D.normalized_tree_law]
    _ = ∫⁻ t, g t ∂strictFiniteBCTreeLaw N := by
      rw [←strictFiniteBCTreeLaw_map_val N (by omega),lintegral_map hg₀ measurable_subtype_coe]
      apply lintegral_congr
      intro t
      exact dite_eq_left t.property

/-- Equal marked laws on the very same strict finite source: a full
uniform cusp pair has the law of the distinguished cusp and a uniform
cusp. The cardinal factors explicitly include both special cusps. -/
theorem actual_finite_full_cusp_pair_eq_origin_row_lintegral
    (U : ClassicalWPSource B) (hRelabel : WP.V5.CuspOpening.ClassicalWPPhysicalCuspRelabeling U)
    (D : ClassicalFiniteWPDictionary B N hs (U.typeData 0 (N+2) hs) F) (hN : 2 ≤ N)
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    let q := ((N+2:ℕ):ℝ≥0∞)
    q⁻¹*q⁻¹ * (∫⁻ t, ∑ i, ∑ j, φ (actualFiniteCuspRankMatrix F N t i j)
      ∂strictFiniteBCTreeLaw N) =
    q⁻¹ * (∫⁻ t, ∑ j, φ (actualFiniteCuspRankMatrix F N t (Fin.last (N+1)) j)
      ∂strictFiniteBCTreeLaw N) := by
  classical
  intro q
  let μ := wpProbability G 0 (N+2)
  let r := Fin.last (N+1)
  let f (i : Fin (N+2)) (X : G.Moduli 0 (N+2) (fun _ => 0)) :=
    ∑ j, φ (liftedLabelledUnitProxyDistance ((U.typeData 0 (N+2) hs).sourceCusps X) i j)
  have hRoot : AEMeasurable (f r) μ := actual_wp_origin_row_sum_aemeasurable D hN φ hφ
  have hRow (i : Fin (N+2)) : AEMeasurable (f i) μ ∧
      (∫⁻ X, f i X ∂μ) = ∫⁻ X, f r X ∂μ := by
    obtain ⟨e,hMP,hP⟩ := original_wp_cusp_row_sum_relabel U hRelabel (N+2) hs i r φ
    refine ⟨(hRoot.comp_quasiMeasurePreserving hMP.quasiMeasurePreserving).congr
      (Eventually.of_forall fun X => (hP X).symm),?_⟩
    exact (lintegral_congr (fun X => hP X)).trans (hMP.lintegral_comp_emb e.measurableEmbedding (f r))
  rw [←actual_wp_pair_sum_lintegral_eq_strict_tree D hN φ hφ,
    ←actual_wp_origin_row_sum_lintegral_eq_strict_tree D hN φ hφ]
  change q⁻¹*q⁻¹ * (∫⁻ X, ∑ i, f i X ∂μ) = q⁻¹*(∫⁻ X, f r X ∂μ)
  rw [lintegral_finsetSum' _ (fun i _ => (hRow i).1)]
  simp_rw [fun i => (hRow i).2]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change q⁻¹*q⁻¹ * (q*(∫⁻ X, f r X ∂μ)) = q⁻¹*(∫⁻ X, f r X ∂μ)
  have hQ0 : q ≠ 0 := by dsimp [q]; positivity
  have hQt : q ≠ ∞ := ENNReal.natCast_ne_top _
  rw [mul_assoc,←mul_assoc q⁻¹ q,ENNReal.inv_mul_cancel hQ0 hQt,one_mul]

end WP.V5.Brownian.BC
