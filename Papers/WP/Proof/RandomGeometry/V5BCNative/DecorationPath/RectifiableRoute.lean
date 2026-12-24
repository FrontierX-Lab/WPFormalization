import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.ActualRoute
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGeometry.AreaRoot
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Concatenate the actual finite decoration legs on the original quotients.
The variation of each resulting curve is bounded by the same Borel
marked-decoration length. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval ENNReal

namespace WP.V5.Brownian.BC.DecorationPath

open Common VertexRoot P0RootProposal RootForestGeometry RootForestEdges
open FiniteChainCompletion CompletionOriginBarrier RootCutGeometry CyclicReroot
open WP.V5.Brownian.BC.Geometry

variable {X : Type*} [MetricSpace X]

private theorem path_variation_le_of_speed {x y : X} (γ : Path x y) (v : ℝ) (hv : 0 ≤ v)
    (hγ : ∀ s t : unitInterval, dist (γ s) (γ t) ≤ dist s t * v) :
    eVariationOn γ.extend (Icc (0:ℝ) 1) ≤ ENNReal.ofReal v := by
  have hLip : LipschitzOnWith v.toNNReal γ.extend (Icc (0:ℝ) 1) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s hs t ht
    rw [γ.extend_apply hs,γ.extend_apply ht,Real.coe_toNNReal _ hv,mul_comm]
    exact hγ ⟨s,hs⟩ ⟨t,ht⟩
  have h := hLip.comp_eVariationOn_le (mapsTo_id (Icc (0:ℝ) 1))
  simp only [Function.comp_id,eVariationOn_id_Icc,sub_zero,ENNReal.ofReal_one,mul_one] at h
  rw [←ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hv] at h
  exact h

private theorem path_trans_variation_le {a b c : X} (γ : Path a b) (δ : Path b c) :
    eVariationOn (γ.trans δ).extend (Icc (0:ℝ) 1) ≤
      eVariationOn γ.extend (Icc (0:ℝ) 1) + eVariationOn δ.extend (Icc (0:ℝ) 1) := by
  have hA := eVariationOn.Icc_add_Icc (γ.trans δ).extend (s := (univ : Set ℝ))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) ≤ 1 by norm_num) (mem_univ (1/2:ℝ))
  simp only [univ_inter] at hA
  rw [←hA]
  apply add_le_add
  · have he : EqOn (γ.trans δ).extend (γ.extend ∘ fun t : ℝ => 2*t) (Icc (0:ℝ) (1/2)) :=
      fun _ ht => Path.extend_trans_of_le_half γ δ ht.2
    rw [eVariationOn.eq_of_eqOn he]
    apply eVariationOn.comp_le_of_monotoneOn γ.extend
    · intro s _ t _ hst
      exact mul_le_mul_of_nonneg_left hst (by norm_num)
    · intro t ht
      exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  · have he : EqOn (γ.trans δ).extend (δ.extend ∘ fun t : ℝ => 2*t-1) (Icc (1/2:ℝ) 1) :=
      fun _ ht => Path.extend_trans_of_half_le γ δ ht.1
    rw [eVariationOn.eq_of_eqOn he]
    apply eVariationOn.comp_le_of_monotoneOn δ.extend
    · intro s _ t _ hst
      linarith only [hst]
    · intro t ht
      exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

private theorem path_of_finite_legs {n : ℕ} (points : Fin (n+1) → X)
    (A : Set X) (c : Fin n → ℝ) (hc : ∀ k, 0 ≤ c k) (h₀ : points 0 ∈ A)
    (hLeg : ∀ k : Fin n, ∃ γ : Path (points k.castSucc) (points k.succ),
      range γ ⊆ A ∧ ∀ s t : unitInterval, dist (γ s) (γ t) ≤ dist s t * c k) :
    ∃ γ : Path (points 0) (points (Fin.last n)), range γ ⊆ A ∧
      eVariationOn γ.extend (Icc (0:ℝ) 1) ≤ ENNReal.ofReal (∑ k, c k) := by
  induction n with
  | zero =>
    refine ⟨Path.refl (points 0),?_,?_⟩
    · rintro _ ⟨t,rfl⟩
      exact h₀
    · have he : EqOn (Path.refl (points 0)).extend (fun _ : ℝ => points 0) (Icc (0:ℝ) 1) := by
        intro t ht
        rw [Path.extend_apply _ ht]
        rfl
      rw [eVariationOn.eq_of_eqOn he]
      simp only [Finset.univ_eq_empty,Finset.sum_empty,ENNReal.ofReal_zero,nonpos_iff_eq_zero]
      apply eVariationOn.constant_on
      rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩
      rfl
  | succ n ih =>
    obtain ⟨γ,hγ,hv⟩ := hLeg 0
    let fs : Fin (n+1) → X := fun i => points i.succ
    let cs : Fin n → ℝ := fun i => c i.succ
    have hLs (k : Fin n) : ∃ δ : Path (fs k.castSucc) (fs k.succ), range δ ⊆ A ∧
        ∀ s t : unitInterval, dist (δ s) (δ t) ≤ dist s t * cs k := by
      simpa only [fs,cs,Fin.succ_castSucc] using hLeg k.succ
    have hFs : fs 0 ∈ A := hγ γ.target_mem_range
    obtain ⟨δ,hδ,hd⟩ := ih fs cs (fun i => hc i.succ) hFs hLs
    refine ⟨γ.trans δ,?_,?_⟩
    · exact (Path.trans_range γ δ).subset.trans (union_subset hγ hδ)
    · apply (path_trans_variation_le γ δ).trans
      rw [Fin.sum_univ_succ, ENNReal.ofReal_add (hc 0)
        (Finset.sum_nonneg (fun i _ => hc i.succ))]
      exact add_le_add (path_variation_le_of_speed γ (c 0) (hc 0) hv) hd

private theorem patchCharge_nonneg (p : PatchShape) (a b : PatchPoint p) :
    0 ≤ patchCharge p a b := by
  unfold patchCharge
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

/-- Continuous rectifiable paths on the original infinite surface and
its genuine finite completion, from the shared area root to the same
chosen cut midpoint, inside their literal marked patch triangles. -/
theorem actual_original_decoration_rectifiable_paths
    (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (j : BlackPort d.1) (h : ℕ) (hH : observationDepth w d hd ≤ h)
    (RInf : ChainMetricRegularity (.inr w))
    (Rf : ChainMetricRegularity (.inl (completion w h))) :
    let φInf (z : PatchPoint d.1) := pieceMap (.inr w) RInf (sourcePatchVertex w d hd z.1) z.2
    let φf (z : PatchPoint d.1) :=
      pieceMap (.inl (completion w h)) Rf (finitePatchVertex w d hd h hH z.1) z.2
    let y := pieceMap (.inl (completion w h)) Rf (finitePortVertex w d hd h hH j)
      (triangleSide 0 (vertexCentre (.inl (completion w h)) (finitePortVertex w d hd h hH j) 0))
    let L := ENNReal.ofReal (cutLength ⟨d.1,(d.2.1,m,j)⟩)
    let D := ENNReal.ofReal (decorationRouteLength ⟨d.1,(d.2.1,m,j)⟩)
    (∃ γ : Path (sourceRecordedPoint w d hd m RInf) (sourcePortPoint w d hd j RInf),
      range γ ⊆ range φInf ∧ eVariationOn γ.extend (Icc (0:ℝ) 1) ≤ L ∧
        eVariationOn γ.extend (Icc (0:ℝ) 1) ≤ D) ∧
    ∃ γ : Path (φf (m.1,m.2.2)) y, range γ ⊆ range φf ∧
      eVariationOn γ.extend (Icc (0:ℝ) 1) ≤ L ∧ eVariationOn γ.extend (Icc (0:ℝ) 1) ≤ D := by
  intro φInf φf y L D
  obtain ⟨n,q,hStart,hEnd,hRoot,hPortInf,hPortf,hExact,hLength,hPathsInf,hPathsFin⟩ :=
    actual_original_decoration_route w d hd m j h hH RInf Rf
  let c (i : Fin n) := patchCharge d.1 (q i.castSucc) (q i.succ)
  have hc (i : Fin n) : 0 ≤ c i := patchCharge_nonneg d.1 _ _
  have hTotal : ENNReal.ofReal (∑ i, c i) ≤ L := ENNReal.ofReal_le_ofReal hLength
  have hReadout : ENNReal.ofReal (∑ i, c i) = D := congrArg ENNReal.ofReal hExact
  obtain ⟨γ,hγ,hVar⟩ := path_of_finite_legs (φInf ∘ q) (range φInf) c hc
    ⟨q 0,rfl⟩ hPathsInf
  obtain ⟨δ,hδ,hVarf⟩ := path_of_finite_legs (φf ∘ q) (range φf) c hc
    ⟨q 0,rfl⟩ hPathsFin
  have h₀ : (φInf ∘ q) 0 = sourceRecordedPoint w d hd m RInf := hRoot
  have h₁ : (φInf ∘ q) (Fin.last n) = sourcePortPoint w d hd j RInf := hPortInf
  have hf₀ : (φf ∘ q) 0 = φf (m.1,m.2.2) := congrArg φf hStart
  have hf₁ : (φf ∘ q) (Fin.last n) = y := hPortf
  exact ⟨⟨γ.cast h₀.symm h₁.symm,hγ,hVar.trans hTotal,hVar.trans_eq hReadout⟩,
    ⟨δ.cast hf₀.symm hf₁.symm,hδ,hVarf.trans hTotal,hVarf.trans_eq hReadout⟩⟩

/-- The real grafted marked patch carries the route on any completion,
with its original cut midpoint and its original finite Borel bound. -/
theorem actual_completed_decoration_rectifiable_path (g : GraftedData) (G : GraftMetricRegularity g)
    (hCell : BlobPatchCell g.patch g.angles) (j : BlackPort g.patch) :
    let φ (z : PatchPoint g.patch) := graftPiece g G (Sum.inl z.1) z.2
    ∃ γ : Path (graftedAreaRoot g G) (graftProjection g G (portChildPoint g j)),
      range γ ⊆ range φ ∧
      eVariationOn γ.extend (Icc (0:ℝ) 1) ≤ ENNReal.ofReal (cutLength ⟨g.patch,(g.angles,g.mark,j)⟩) ∧
      eVariationOn γ.extend (Icc (0:ℝ) 1) ≤
        ENNReal.ofReal (decorationRouteLength ⟨g.patch,(g.angles,g.mark,j)⟩) := by
  intro φ
  obtain ⟨n,q,hStart,hEnd,hExact,hLength,hPaths⟩ := actual_all_completions_share_decoration_route
    g.patch g.angles g.mark hCell.2.2 j
  let c (i : Fin n) := patchCharge g.patch (q i.castSucc) (q i.succ)
  let hp := mark_associatedCount_pos g.patch g.mark
  obtain ⟨γ,hγ,hVar⟩ := path_of_finite_legs (φ ∘ q) (range φ) c
    (fun _ => patchCharge_nonneg g.patch _ _) ⟨q 0,rfl⟩ (hPaths g.children G)
  have h₀ : (φ ∘ q) 0 = graftedAreaRoot g G := congrArg φ hStart
  have h₁ : (φ ∘ q) (Fin.last n) = graftProjection g G (portChildPoint g j) := by
    change φ (q ⟨n,by omega⟩) = _
    rw [hEnd]
    exact port_midpoints_same_projection g hp j G
  exact ⟨γ.cast h₀.symm h₁.symm,hγ,hVar.trans (ENNReal.ofReal_le_ofReal hLength),
    hVar.trans_eq (congrArg ENNReal.ofReal hExact)⟩

open FiniteAnySidePriorProposal FiniteUniformRootMark in
/-- The actual finite marked source carries the proved route on its
original quotient. The chosen port is the same physical midpoint under
the full marked-forest isometry. -/
theorem actual_original_marked_finite_decoration_rectifiable_path
    (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hRep : FiniteMarkedForestRepresents q d) (R : RegularGluing (.inl (forgetMark q)))
    (j : BlackPort d.1) :
    let g := finiteGraftedData d
    ∃ (G : GraftMetricRegularity g)
      (F : GluedSurface (.inl (forgetMark q)) R.metric ≃ᵢ GraftedSurface g G),
      MeasureTheory.MeasurePreserving F (gluedArea (.inl (forgetMark q)) R.metric) (graftedArea g G) ∧
      ∃ γ : Path (pieceMap (.inl (forgetMark q)) R.metric (finiteMarkedVertex q) q.2.2.2.2)
          (F.symm (graftProjection g G (portChildPoint g j))),
        range γ ⊆ range (fun z : PatchPoint g.patch => F.symm (graftPiece g G (Sum.inl z.1) z.2)) ∧
        eVariationOn γ.extend (Icc (0:ℝ) 1) ≤ ENNReal.ofReal (cutLength ⟨d.1,(d.2.1.1,d.2.1.2,j)⟩) := by
  intro g
  obtain ⟨G,F,hArea,hRoot⟩ := FiniteForestGeometry.actual_finite_representation_isometry q d hq hRep R
  obtain ⟨γ,hRange,hVar⟩ := actual_completed_decoration_rectifiable_path g G hRep.1 j
  let δ := γ.map F.symm.isometry.continuous
  have h₀ : pieceMap (.inl (forgetMark q)) R.metric (finiteMarkedVertex q) q.2.2.2.2 =
      F.symm (graftedAreaRoot g G) := by
    rw [←hRoot,F.symm_apply_apply]
  refine ⟨G,F,hArea,δ.cast h₀ rfl,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    obtain ⟨z,hz⟩ := hRange (mem_range_self s)
    exact ⟨z,congrArg F.symm hz⟩
  · have hEq : EqOn δ.extend (F.symm ∘ γ.extend) (Icc (0:ℝ) 1) := by
      intro t ht
      rw [Function.comp_apply,δ.extend_apply ht,γ.extend_apply ht]
      rfl
    change eVariationOn δ.extend (Icc (0:ℝ) 1) ≤ _
    rw [eVariationOn.eq_of_eqOn hEq]
    have h := F.symm.isometry.lipschitzWith.lipschitzOnWith.comp_eVariationOn_le
      (mapsTo_univ γ.extend (Icc (0:ℝ) 1))
    simp only [ENNReal.coe_one,one_mul] at h
    change _ ≤ ENNReal.ofReal (cutLength ⟨g.patch,(g.angles,g.mark,j)⟩)
    exact h.trans hVar.1

end WP.V5.Brownian.BC.DecorationPath
