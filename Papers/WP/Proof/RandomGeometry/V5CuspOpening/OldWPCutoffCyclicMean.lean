import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPCutoffTrial
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPCyclicAtlas
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPLabelLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicBoundaryOrder.Coherence
import Papers.WP.Proof.Geometry.ActualCuspCutoff.BadCuspMean

/-! The exact successive leaf charts of a finite old WP sample, used to
average the N.1 cutoff test over the non-origin physical cusps. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.CyclicReroot WP.V5.Brownian.BC.VertexRoot

/-- Advance a strict old angular tree to the next actual leaf, any
finite number of times. -/
def oldTreeStrictAfter : ℕ → StrictFiniteTree 0 → StrictFiniteTree 0
  | 0, t => t
  | k+1, t => let u := oldTreeStrictAfter k t
    ⟨successorFiniteTree u.val,(successorCoordinates_free_iff u.val.1 u.val.2).mpr u.property⟩

theorem old_tree_strict_after_val (t : StrictFiniteTree 0) (k : ℕ) :
    (oldTreeStrictAfter k t).val = successorFiniteTree^[k] t.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change successorFiniteTree (oldTreeStrictAfter k t).val = _
    rw [ih,Function.iterate_succ_apply']

/-- The checked geometric leaf reindexing through all intermediate
strict angular cells of the same old surface. -/
def oldTreeLeafAfter (t : StrictFiniteTree 0) :
    (k : ℕ) → LeafIndex t.val.1 ≃ LeafIndex (oldTreeStrictAfter k t).val.1
  | 0 => Equiv.refl _
  | k+1 => (oldTreeLeafAfter t k).trans (successorLeafEquiv (oldTreeStrictAfter k t).val.1)

private theorem old_tree_next_rank_of_pos (s : Shape) (i : LeafIndex s)
    (h : 0 < (leafOrder s i).val) :
    (leafOrder (successorShape s) (successorLeafEquiv s i)).val+1 = (leafOrder s i).val := by
  cases i with
  | inl u =>
    rw [leafOrder_incoming] at h
    omega
  | inr i =>
    rw [successorLeafOrdered_rank,inverseRotate_nonroot,leafOrder_nonroot_val]
    simp only [Fin.val_castSucc, Nat.add_comm]

theorem old_tree_leaf_after_rank (t : StrictFiniteTree 0) (i : LeafIndex t.val.1)
    (k : ℕ) (hk : k ≤ (leafOrder t.val.1 i).val) :
    (leafOrder (oldTreeStrictAfter k t).val.1 (oldTreeLeafAfter t k i)).val+k =
      (leafOrder t.val.1 i).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hPrev := ih (Nat.le_of_succ_le hk)
    have hPos : 0 < (leafOrder (oldTreeStrictAfter k t).val.1 (oldTreeLeafAfter t k i)).val := by omega
    have hNext := old_tree_next_rank_of_pos (oldTreeStrictAfter k t).val.1 (oldTreeLeafAfter t k i) hPos
    change (leafOrder (successorShape (oldTreeStrictAfter k t).val.1)
      (successorLeafEquiv (oldTreeStrictAfter k t).val.1 (oldTreeLeafAfter t k i))).val+(k+1) = _
    omega

/-- Each original physical leaf becomes root at its original boundary
rank. In particular the (N+1) iterations count each non-origin cusp once. -/
theorem old_tree_leaf_after_at_original_rank (t : StrictFiniteTree 0) (i : LeafIndex t.val.1) :
    oldTreeLeafAfter t (leafOrder t.val.1 i).val i = Sum.inl () := by
  have he := old_tree_leaf_after_rank t i (leafOrder t.val.1 i).val le_rfl
  apply (leafOrder (oldTreeStrictAfter (leafOrder t.val.1 i).val t).val.1).injective
  apply Fin.ext
  rw [leafOrder_incoming]
  omega

/-- Intrinsic cutoff feasibility at the literal folded leaf of the
same realized strict old code. -/
def oldTreeLeafCutoff (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (i : LeafIndex t.val.1) (M : NNReal) (a E : ENNReal) : Prop :=
  let R := F.realize t
  let v := actualLeafVertex t.val i
  let hv : IsLeaf (.inl t.val) v := actual_vertexAngles_leaf t.val i
  letI := R.cusps.discrete
  letI := R.cusps.free
  HasOriginalCuspCutoff R.cusps.lift.group (oldTreeCuspDeck R v hv) M a E

theorem old_tree_leaf_cutoff_after_iff (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (i : LeafIndex t.val.1) (M : NNReal) (a E : ENNReal) (k : ℕ) :
    oldTreeLeafCutoff F t i M a E ↔
      oldTreeLeafCutoff F (oldTreeStrictAfter k t) (oldTreeLeafAfter t k i) M a E := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply ih.trans
    let u := oldTreeStrictAfter k t
    let j := oldTreeLeafAfter t k i
    let v := actualLeafVertex u.val j
    let hv : IsLeaf (.inl u.val) v := actual_vertexAngles_leaf u.val j
    let s : StrictFiniteTree 0 := ⟨successorFiniteTree u.val,
      (successorCoordinates_free_iff u.val.1 u.val.2).mpr u.property⟩
    let R := F.realize s
    let _ := R.cusps.discrete
    let _ := R.cusps.free
    let v' := actualLeafVertex s.val (successorLeafEquiv u.val.1 j)
    have hVertex : successorGeometricVertexEquiv u.val v = v' :=
      successorGeometricVertex_leaf u.val j
    let h' : IsLeaf (.inl s.val) v' := actual_vertexAngles_leaf s.val _
    let hNext : IsLeaf (.inl s.val) (successorGeometricVertexEquiv u.val v) := hVertex.symm ▸ h'
    let next : {z : Vertex (.inl s.val) // IsLeaf (.inl s.val) z} :=
      ⟨successorGeometricVertexEquiv u.val v,hNext⟩
    let target : {z : Vertex (.inl s.val) // IsLeaf (.inl s.val) z} := ⟨v',h'⟩
    let test (x : {z : Vertex (.inl s.val) // IsLeaf (.inl s.val) z}) : Prop :=
      HasOriginalCuspCutoff R.cusps.lift.group (oldTreeCuspDeck R x.val x.property) M a E
    have hMatch : next = target := Subtype.ext hVertex
    have h : oldTreeLeafCutoff F u j M a E ↔ test next :=
      old_wp_cycle_cusp_cutoff_iff F u.val u.property v hv M a E
    have hTarget : test next ↔ test target := (congrArg test hMatch).to_iff
    exact h.trans hTarget

theorem old_tree_root_leaf_cutoff_iff (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (M : NNReal) (a E : ENNReal) :
    oldTreeLeafCutoff F t (Sum.inl ()) M a E ↔ t.val ∈ oldTreeRootCutoffSuccess M a E := by
  let R := F.realize t
  let _ := R.cusps.discrete
  let _ := R.cusps.free
  have hRoot : R.leafLabels 0 = ⟨actualLeafVertex t.val (Sum.inl ()),actual_vertexAngles_leaf t.val _⟩ := by
    apply Subtype.ext
    exact R.rootLabel
  have hDeck := old_tree_cusp_deck_eq_atlas R 0
  rw [hRoot] at hDeck
  change HasOriginalCuspCutoff R.cusps.lift.group
    (oldTreeCuspDeck R (actualLeafVertex t.val (Sum.inl ())) _) M a E ↔ _
  rw [hDeck]
  refine (old_tree_root_cutoff_iff_exists_trial F t M a E).trans ?_
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨(t,f),hf,rfl⟩
  · rintro ⟨⟨u,f⟩,hf,he⟩
    obtain rfl : u = t := Subtype.ext he
    exact ⟨f,hf⟩

/-- The N.1 test read at the old fixed root after (k) iterations is
exactly the intrinsic test at the old physical cusp of rank (k). -/
theorem old_tree_cutoff_readout_at_leaf_rank (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (i : LeafIndex t.val.1) (M : NNReal) (a E : ENNReal) :
    oldTreeLeafCutoff F t i M a E ↔
      successorFiniteTree^[(leafOrder t.val.1 i).val] t.val ∈ oldTreeRootCutoffSuccess M a E := by
  let k := (leafOrder t.val.1 i).val
  have h := old_tree_leaf_cutoff_after_iff F t i M a E k
  rw [old_tree_leaf_after_at_original_rank t i] at h
  exact h.trans ((old_tree_root_leaf_cutoff_iff F (oldTreeStrictAfter k t) M a E).trans
    (by rw [old_tree_strict_after_val]))


section OriginalWP

universe u v w

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral.PlanarCutoffs

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {S : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N+2)} {W : ClassicalWPTypeSource S 0 (N+2) hs}
  {F : ClassicalFiniteGeometrySource}

/-- The fixed-size old angular law really is finite, from its original
normalized old WP pushforward. -/
theorem old_wp_angular_law_finite (D : ClassicalFiniteWPDictionary S N hs W F) :
    IsFiniteMeasure (fixedSizeTreeMeasure 0 N) := by
  rw [←D.normalized_tree_law]
  let _ := WP.RandomGeometry.wpProbability_isFinite G 0 (N+2)
  infer_instance

/-- Original labels really include every cyclic recoding of the exact
cutoff trial. This injection ignores only the non-leaf origin cusp. -/
private theorem old_wp_cyclic_cutoff_to_physical_ae
    (D : ClassicalFiniteWPDictionary S N hs W F) (M : NNReal) (a E : ℝ≥0∞) :
    ∀ᵐ X ∂wpProbability G 0 (N+2),
      ∃ j : Fin (N+1) → Fin (N+2), Function.Injective j ∧
        ∀ k, let C := W.sourceCusps X
          let _ := C.discrete
          let _ := C.free
          HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels (j k))) M a E ↔
            successorFiniteTree^[k.val] (D.encode X).1 ∈ oldTreeRootCutoffSuccess M a E := by
  filter_upwards [old_wp_original_cusp_cutoff_matches_tree_ae D] with X hX
  obtain ⟨ht,hN,hTests⟩ := hX
  let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
  let R := F.realize t
  let _ := R.cusps.discrete
  let _ := R.cusps.free
  let i (k : Fin (N+1)) : LeafIndex t.val.1 :=
    (leafOrder t.val.1).symm (Fin.cast (congrArg (fun n => n+1) hN.symm) k)
  let v (k : Fin (N+1)) : {v : Vertex (.inl t.val) // IsLeaf (.inl t.val) v} :=
    ⟨actualLeafVertex t.val (i k),actual_vertexAngles_leaf t.val (i k)⟩
  let p (k : Fin (N+1)) := R.leafLabels.symm (v k)
  let e := Equiv.ofBijective (labelMap N (D.encode X).2) (labelMap_bijective N (D.encode X).2)
  let j (k : Fin (N+1)) :=
    e.symm (Fin.cast (congrArg (fun n => n+2) hN) (p k).castSucc)
  have hi : Function.Injective i := by
    intro k l he
    have h := (leafOrder t.val.1).symm.injective he
    exact Fin.ext (congrArg (fun q : Fin (t.val.1.numLeaves+1) => q.val) h)
  have hv : Function.Injective v := by
    intro k l he
    apply hi
    have h := congrArg Subtype.val he
    change actualLeafVertex t.val (i k) = actualLeafVertex t.val (i l) at h
    unfold actualLeafVertex at h
    exact Sum.inr_injective ((vertexPartitionEquiv t.val.1).injective
      ((vertexIndexEquiv t.val).injective h))
  have hj : Function.Injective j := by
    intro k l he
    have h := e.symm.injective he
    apply hv
    apply R.leafLabels.symm.injective
    exact Fin.ext (congrArg (fun q : Fin (N+2) => q.val) h)
  refine ⟨j,hj,?_⟩
  intro k
  have hLabel : Fin.cast (congrArg (fun n => n+2) hN.symm)
      (labelMap N (D.encode X).2 (j k)) = (p k).castSucc := by
    change Fin.cast (congrArg (fun n => n+2) hN.symm)
      (e (e.symm (Fin.cast (congrArg (fun n => n+2) hN) (p k).castSucc))) = _
    rw [e.apply_symm_apply,Fin.cast_cast]
    rfl
  have hp : R.leafLabels (p k) = v k := R.leafLabels.apply_symm_apply (v k)
  have hDeck : oldTreeCuspDeck R (v k).val (v k).property =
      R.cusps.atlas.generator (R.cusps.labels (p k).castSucc) :=
    (congrArg (fun v => oldTreeCuspDeck R v.val v.property) hp.symm).trans
      (old_tree_cusp_deck_eq_atlas R (p k))
  have hPhysical := hTests (j k) M a E
  dsimp only at hPhysical
  rw [hLabel,←hDeck] at hPhysical
  have hRead := old_tree_cutoff_readout_at_leaf_rank F t (i k) M a E
  have hRank : (leafOrder t.val.1 (i k)).val = k.val := by
    change (leafOrder t.val.1 ((leafOrder t.val.1).symm _)).val = k.val
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hRank] at hRead
  exact hPhysical.trans hRead

/-- Apply Choquet's analytic-set completion theorem to the exact N.1 old
trial graph, then derive the failure bound from averaging the literal old
physical cusps of the same WP sample. The factor accounts for the origin
cusp, which is absent from the leaf rotation. -/
theorem old_wp_root_cutoff_borel_rejection_le_physical_mean
    (D : ClassicalFiniteWPDictionary S N hs W F) (M : NNReal) (a E : ℝ≥0∞)
    (hChoquet : ∀ (Q : Set FiniteTree), AnalyticSet Q →
      NullMeasurableSet Q (fixedSizeTreeMeasure 0 N)) :
    let μ := wpProbability G 0 (N+2)
    let bad (X : G.Moduli 0 (N+2) (fun _ => 0)) (j : Fin (N+2)) :=
      let C := W.sourceCusps X
      let _ := C.discrete
      let _ := C.free
      ¬ HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M a E
    ∃ B : Set (G.Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧
      {X | bad X 0} ⊆ B ∧
      μ B ≤ ((N+1 : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ X, ((Finset.univ.filter (bad X)).card : ℝ≥0∞) ∂μ := by
  let Ω := G.Moduli 0 (N+2) (fun _ => 0)
  let μ := wpProbability G 0 (N+2)
  let ν := fixedSizeTreeMeasure 0 N
  let bad (X : Ω) (j : Fin (N+2)) :=
    let C := W.sourceCusps X
    let _ := C.discrete
    let _ := C.free
    ¬ HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M a E
  let Q := (oldTreeRootCutoffSuccess M a E)ᶜ
  have hCode := hChoquet _ (analyticSet_old_tree_root_cutoff_success M a E)
  obtain ⟨B,hB,hBad,hMass⟩ := old_wp_root_cutoff_borel_rejection D M a E hCode
  have hNull : NullMeasurableSet Q ν := hCode.compl
  let U := toMeasurable ν Q
  let recode (k : Fin (N+1)) (X : Ω) := successorFiniteTree^[k.val] (D.encode X).1
  have hLaw (k : Fin (N+1)) : MeasurePreserving (recode k) μ ν :=
    ⟨(measurable_successor_opening_tree.iterate k.val).comp
      (measurable_fst.comp D.measurable_encode),old_wp_tree_next_cusp_law D k.val⟩
  have hAlmost : ∀ᵐ X ∂μ, ∀ k, recode k X ∈ U ↔ recode k X ∈ Q := by
    apply ae_all_iff.mpr
    intro k
    exact (hLaw k).quasiMeasurePreserving.ae hNull.toMeasurable_ae_eq.mem_iff
  let approx (X : Ω) (k : Fin (N+1)) := recode k X ∈ U
  have hApprox (k : Fin (N+1)) : MeasurableSet {X | approx X k} :=
    (hLaw k).measurable (measurableSet_toMeasurable ν Q)
  have hEqMass (k : Fin (N+1)) : μ {X | approx X k} = μ B := by
    change μ (recode k ⁻¹' U) = _
    rw [←Measure.map_apply (hLaw k).measurable (measurableSet_toMeasurable ν Q),
      (hLaw k).map_eq,measure_toMeasurable]
    exact hMass.symm
  have hMean : meanBadLabelFraction μ (N+1) approx = μ B := by
    rw [mean_bad_labels_eq_mean_event_measures μ (N+1) approx hApprox]
    simp_rw [hEqMass]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
    rw [ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top (N+1)),one_mul]
  refine ⟨B,hB,hBad,?_⟩
  rw [←hMean]
  unfold meanBadLabelFraction
  apply mul_le_mul' le_rfl
  apply lintegral_mono_ae
  filter_upwards [hAlmost, old_wp_cyclic_cutoff_to_physical_ae D M a E] with X hX hPhysical
  obtain ⟨j,hj,hTests⟩ := hPhysical
  have hsub : (Finset.univ.filter (approx X)).image j ⊆ Finset.univ.filter (bad X) := by
    intro q hq
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hq
    have hFail : recode k X ∈ Q := (hX k).mp (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hTests k).not.mpr hFail⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hj] at hcard
  exact_mod_cast hcard


open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.CuspRelative

/-- Outside the actual Borel old screen used by P.3, the same normalized
old tile admits a cutoff within the original energy and area budgets. -/
theorem old_wp_opening_cutoff_borel_screen
    (D : ClassicalFiniteWPDictionary S N hs W F) (M : NNReal) (a E : ℝ≥0∞)
    (hChoquet : ∀ (Q : Set FiniteTree), AnalyticSet Q →
      NullMeasurableSet Q (fixedSizeTreeMeasure 0 N)) :
    let μ := wpProbability G 0 (N+2)
    let bad (X : G.Moduli 0 (N+2) (fun _ => 0)) (j : Fin (N+2)) :=
      let C := W.sourceCusps X
      let _ := C.discrete
      let _ := C.free
      ¬ HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M a E
    ∃ B : Set (G.Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧
      μ B ≤ (((N+2 : ℕ) : ℝ≥0∞)*((N+1 : ℕ) : ℝ≥0∞)⁻¹)*meanBadLabelFraction μ (N+2) bad ∧
      ∀ᵐ X ∂μ, X ∉ B →
        ∃ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
          let R := F.realize ⟨(D.encode X).1,ht⟩
          let Δ := R.cusps.lift.group
          let _ := R.cusps.discrete
          let _ := R.cusps.free
          ∃ ψ : OrbitSurface Δ → ℝ, LipschitzWith M ψ ∧ (∀ q, ψ q ∈ Icc (0:ℝ) 1) ∧
            weakEnergy Δ (fun q => (ψ q:ℂ)) ≤ E ∧
            OrbitSurface.area Δ (Function.support ψ) ≤ a ∧
            ∀ H ≥ (0:ℝ), ∀ y ≥ H+2+1/capCircumference, ∀ (hy : 0 < y) (x : ℝ),
              ψ (OrbitSurface.projection Δ (openingRailPoint x y hy)) = 1 := by
  dsimp only
  obtain ⟨B,hB,hBad,hMass⟩ := old_wp_root_cutoff_borel_rejection_le_physical_mean D M a E hChoquet
  refine ⟨B,hB,hMass.trans_eq ?_,?_⟩
  · unfold meanBadLabelFraction
    have hNorm (s : ℝ≥0∞) :
        ((N+2 : ℕ) : ℝ≥0∞)*((N+1 : ℕ) : ℝ≥0∞)⁻¹*
            (((N+2 : ℕ) : ℝ≥0∞)⁻¹ * s) = ((N+1 : ℕ) : ℝ≥0∞)⁻¹*s := by
      calc
        _ = ((N+1 : ℕ) : ℝ≥0∞)⁻¹*
            ((((N+2 : ℕ) : ℝ≥0∞)⁻¹*((N+2 : ℕ) : ℝ≥0∞))*s) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top (N+2)),
          one_mul]
    rw [hNorm]
    congr 1
    apply lintegral_congr
    intro X
    exact congrArg (fun s : Finset (Fin (N+2)) => (s.card : ℝ≥0∞)) (by
      ext j
      simp only [Finset.mem_filter])
  · filter_upwards [old_wp_opening_cutoff_transport_ae D] with X hTransport
    intro hX
    let C := W.sourceCusps X
    let _ := C.discrete
    let _ := C.free
    have hCutoff : HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels 0)) M a E :=
      not_not.mp fun h => hX (hBad h)
    obtain ⟨φ,hLip,hRange,hOne,hArea,hEnergy⟩ := hCutoff
    obtain ⟨ht,_,_,hTile⟩ := hTransport
    obtain ⟨ψ,hψ,hRange',_,hEnergy',hArea',hStrip⟩ := hTile φ M hLip
      (hOne.mono subset_closure)
    refine ⟨ht,ψ,hψ,?_,hEnergy'.trans_le hEnergy,hArea'.trans_le hArea,hStrip⟩
    intro q
    have hq : ψ q ∈ range φ := hRange' ▸ mem_range_self _
    obtain ⟨p,hp⟩ := hq
    exact hp ▸ hRange p

end OriginalWP

end WP.V5.CuspOpening
