import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainRegularSlices
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalDomainFiniteGeneration
import Papers.WP.Proof.Local.ConformalWitness.OneBoundaryAtlas.ActualAtlas
import Papers.WP.Proof.External.CompactOrientedSubsurfaceClassification

/-! Signed local charts describe the genuine half-space atlas of the
actual domains in (X.5) and (X.6), including transverse corners. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

open Set Metric Topology Filter
open scoped UpperHalfPlane MatrixGroups Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.OneBoundaryAtlas

/-- At each physical boundary point a chart carries the open side to
the positive coordinate half-space. -/
def HasTopologicalSignedBoundary {X : Type*} [TopologicalSpace X] (D : Set X) : Prop :=
  ∀ q ∈ frontier D, ∃ e : OpenPartialHomeomorph X (ℝ × ℝ),
    q ∈ e.source ∧ e.IsImage D {t | 0 < t.2}

private theorem actual_signed_chart_of_native_lift
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (D : Set (OrbitSurface Γ)) (z : ℍ)
    (W : Set ℂ) (hW : IsOpen W) (hzW : (z : ℂ) ∈ W)
    (a : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (ha : (z : ℂ) ∈ a.source)
    (hSign : ∀ w : ℍ, (w : ℂ) ∈ W → (OrbitSurface.projection Γ w ∈ D ↔
      0 < (a (w : ℂ)).2)) :
    ∃ e : OpenPartialHomeomorph (OrbitSurface Γ) (ℝ × ℝ),
      OrbitSurface.projection Γ z ∈ e.source ∧ e.IsImage D {t | 0 < t.2} := by
  obtain ⟨r,hr,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
  let B := ball z r
  let : Nonempty B := ⟨⟨z,mem_ball_self hr⟩⟩
  let f : B → OrbitSurface Γ := fun w => OrbitSurface.projection Γ w.val
  have hf : IsOpenEmbedding f := by
    refine ⟨hIso.isEmbedding, ?_⟩
    rw [show range f = OrbitSurface.projection Γ '' B from by ext q; exact
      ⟨fun ⟨w,hw⟩ => ⟨w.val,w.property,hw⟩, fun ⟨w,hw,hq⟩ => ⟨⟨w,hw⟩,hq⟩⟩]
    exact (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ isOpen_ball
  let u : B → ℂ := fun w => (w.val : ℂ)
  have hu : IsOpenEmbedding u :=
    UpperHalfPlane.isOpenEmbedding_coe.comp (isOpen_ball.isOpenEmbedding_subtypeVal)
  let F := hf.toOpenPartialHomeomorph f
  let U := hu.toOpenPartialHomeomorph u
  let e := (F.symm.trans U).trans (a.restrOpen W hW)
  have hF (w : B) : f w ∈ F.target := ⟨w,mem_univ _,rfl⟩
  have hInv (w : B) : F.symm (f w) = w := F.left_inv (mem_univ _)
  let w : B := ⟨z,mem_ball_self hr⟩
  refine ⟨e, ?_, ?_⟩
  · change (f w ∈ F.target ∧ F.symm (f w) ∈ U.source) ∧
      U (F.symm (f w)) ∈ (a.restrOpen W hW).source
    rw [hInv w]
    exact ⟨⟨hF w,mem_univ _⟩,⟨ha,hzW⟩⟩
  · intro p hp
    change (p ∈ F.target ∧ F.symm p ∈ U.source) ∧
      U (F.symm p) ∈ (a.restrOpen W hW).source at hp
    obtain ⟨v,_,hv⟩ := hp.1.1
    change f v = p at hv
    subst p
    rw [hInv v] at hp
    change 0 < (a (u (F.symm (f v)))).2 ↔ f v ∈ D
    rw [hInv v]
    exact (hSign v.val hp.2.2).symm


/-- Actual smooth defining functions give signed topological charts. -/
theorem actual_smooth_domain_signed_boundary
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (D : Set (OrbitSurface Γ)) (hSmooth : HasNativeSmoothBoundary Γ D)
    : HasTopologicalSignedBoundary D := by
  intro q hq
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  obtain ⟨W,g,hW,hzW,hg,_,hNZ,hSign⟩ := hSmooth z hq
  have hDiff : ContDiffAt ℝ 1 g (z : ℂ) :=
    (hg.contDiffAt (hW.mem_nhds hzW)).of_le (by norm_num)
  obtain ⟨a,ha,hFirst,_⟩ := exists_real_regular_level_chart g z hDiff hNZ
  refine actual_signed_chart_of_native_lift Γ D z W hW hzW
    (a.transHomeomorph (Homeomorph.prodComm ℝ ℝ)) ha ?_
  intro w hw
  change OrbitSurface.projection Γ w ∈ D ↔ 0 < (a (w : ℂ)).1
  rw [hFirst]
  exact hSign w hw

/-- The union of the two positive coordinate half-planes is a positive
half-plane under this whole-plane homeomorphism. -/
private def transverseUnionHalfPlane : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1 - p.2, max p.1 p.2)
  invFun p := (p.2 + min p.1 0, p.2 - max p.1 0)
  left_inv := by
    rintro ⟨a,b⟩
    rcases le_total a b with h | h
    · have h' := sub_nonpos.mpr h
      apply Prod.ext <;> dsimp <;>
        simp only [max_eq_right h, max_eq_right h', min_eq_left h'] <;> ring
    · have h' := sub_nonneg.mpr h
      apply Prod.ext <;> dsimp <;>
        simp only [max_eq_left h, max_eq_left h', min_eq_right h'] <;> ring
  right_inv := by
    rintro ⟨v,u⟩
    rcases le_total v 0 with h | h
    · apply Prod.ext
      · dsimp
        simp only [min_eq_left h, max_eq_right h, sub_zero]
        ring
      · dsimp
        rw [min_eq_left h, max_eq_right h, sub_zero, max_eq_right (by linarith)]
    · apply Prod.ext
      · dsimp
        simp only [min_eq_right h, max_eq_left h, add_zero]
        ring
      · dsimp
        rw [min_eq_right h, max_eq_left h, add_zero, max_eq_left (by linarith)]
  continuous_toFun :=
    (continuous_fst.sub continuous_snd).prodMk (continuous_fst.max continuous_snd)
  continuous_invFun :=
    (continuous_snd.add (continuous_fst.min continuous_const)).prodMk
      (continuous_snd.sub (continuous_fst.max continuous_const))

private theorem signed_boundary_union_away {X : Type*} [TopologicalSpace X]
    (D K : Set X) (hSigned : HasTopologicalSignedBoundary D)
    (q : X) (hq : q ∈ frontier D) (hAway : q ∉ closure K) :
    ∃ e : OpenPartialHomeomorph X (ℝ × ℝ), q ∈ e.source ∧
      e.IsImage (D ∪ K) {t | 0 < t.2} := by
  obtain ⟨e, he, hImage⟩ := hSigned q hq
  let e' := e.restrOpen (closure K)ᶜ isClosed_closure.isOpen_compl
  refine ⟨e', ⟨he,hAway⟩, ?_⟩
  intro p hp
  change p ∈ e.source ∧ p ∉ closure K at hp
  change 0 < (e p).2 ↔ p ∈ D ∨ p ∈ K
  exact (hImage hp.1).trans (or_iff_left (fun h => hp.2 (subset_closure h))).symm

/-- A transverse union has genuine signed boundary charts at its original
corners and along its original smooth arcs. -/
theorem actual_transverse_domain_union_signed_boundary
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (D K : Set (OrbitSurface Γ)) (hD : IsOpen D) (hK : IsOpen K)
    (hDSmooth : HasNativeSmoothBoundary Γ D) (hKSmooth : HasNativeSmoothBoundary Γ K)
    (hCross : NativeBoundariesTransverse Γ D K) :
    HasTopologicalSignedBoundary (D ∪ K) := by
  intro q hq
  have hn : q ∉ D ∪ K := by
    rw [(hD.union hK).frontier_eq] at hq
    exact hq.2
  have hFront : q ∈ frontier D ∨ q ∈ frontier K := by
    rcases frontier_union_subset D K hq with hh | hh
    · exact Or.inl hh.1
    · exact Or.inr hh.2
  by_cases hqD : q ∈ frontier D
  · by_cases hqK : q ∈ frontier K
    · obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
      obtain ⟨W,a,b,hW,hzW,_,_,hAd,hBd,hInj,hDefA,hDefB⟩ := hCross z hqD hqK
      obtain ⟨e,he,hE,_⟩ := exists_real_regular_pair_chart a b z hAd hBd hInj
      refine actual_signed_chart_of_native_lift Γ (D ∪ K) z W hW hzW
        (e.transHomeomorph transverseUnionHalfPlane) he ?_
      intro w hw
      change (OrbitSurface.projection Γ w ∈ D ∨ OrbitSurface.projection Γ w ∈ K) ↔
        0 < max (e (w : ℂ)).1 (e (w : ℂ)).2
      rw [hE, hDefA w hw, hDefB w hw, lt_max_iff]
    · have hAway : q ∉ closure K := fun h => hqK (hK.frontier_eq ▸ ⟨h, fun hk => hn (Or.inr hk)⟩)
      exact signed_boundary_union_away D K (actual_smooth_domain_signed_boundary Γ D hDSmooth) q hqD hAway
  · have hqK := hFront.resolve_left hqD
    have hAway : q ∉ closure D := fun h => hqD (hD.frontier_eq ▸ ⟨h, fun hd => hn (Or.inl hd)⟩)
    rw [union_comm]
    exact signed_boundary_union_away K D (actual_smooth_domain_signed_boundary Γ K hKSmooth) q hqK hAway

private theorem restrict_signed_domain_chart {X : Type} [TopologicalSpace X]
    (D : Set X) (hD : IsOpen D) (e : OpenPartialHomeomorph X (ℝ × ℝ))
    (hE : e.IsImage D (univ ×ˢ Ioi (0 : ℝ))) (p : closure D) (hp : p.val ∈ e.source) :
    ∃ c : OpenPartialHomeomorph (closure D) (EuclideanHalfSpace 2),
      p ∈ c.source ∧ ∀ q ∈ c.source, (c q).val 0 = 0 ↔ q.val ∈ frontier D := by
  let K := closure D
  let M := ℝ × Ici (0 : ℝ)
  let i : M → ℝ × ℝ := fun a => (a.1,a.2.val)
  let A : Set K := Subtype.val ⁻¹' e.source
  let B : Set M := i ⁻¹' e.target
  have hi : Continuous i := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hA : IsOpen A := e.open_source.preimage continuous_subtype_val
  have hB : IsOpen B := e.open_target.preimage hi
  have hC : e.IsImage K (univ ×ˢ Ici (0 : ℝ)) := by
    simpa only [closure_prod_eq, closure_univ, closure_Ioi, K] using hE.closure
  have hZ (q : K) (hq : q.val ∈ e.source) :
      (e q.val).2 = 0 ↔ q.val ∈ frontier D := by
    rw [hD.frontier_eq]
    exact ⟨fun h => ⟨q.property, fun hqD =>
        lt_irrefl (0 : ℝ) (h ▸ ((hE hq).mpr hqD).2)⟩,
      fun h => le_antisymm (le_of_not_gt (fun hn => h.2 ((hE hq).mp ⟨mem_univ _, hn⟩)))
        (((hC hq).mpr q.property).2)⟩
  let f₀ (q : A) : ℝ × ℝ := e q.val.val
  let f (q : A) : B :=
    ⟨( (f₀ q).1, ⟨(f₀ q).2, ((hC q.property).mpr q.val.property).2⟩),
      e.map_source q.property⟩
  let g₀ (v : B) : X := e.symm (i v.val)
  let g (v : B) : A :=
    ⟨⟨g₀ v, (hC.symm v.property).mpr ⟨mem_univ _,v.val.2.property⟩⟩,
      e.map_target v.property⟩
  have hf₀ : Continuous f₀ := e.continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) (fun q : A => q.property)
  have hg₀ : Continuous g₀ := e.symm.continuousOn.comp_continuous
    (hi.comp continuous_subtype_val) (fun v : B => v.property)
  let E : A ≃ₜ B := {
    toFun := f
    invFun := g
    left_inv := fun q => Subtype.ext (Subtype.ext (e.left_inv q.property))
    right_inv := fun v => by
      have hv := e.right_inv v.property
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun p : ℝ × ℝ => p.1) hv
      · apply Subtype.ext
        exact congrArg (fun p : ℝ × ℝ => p.2) hv
    continuous_toFun := (hf₀.fst.prodMk (hf₀.snd.subtype_mk _)).subtype_mk _
    continuous_invFun := (hg₀.subtype_mk _).subtype_mk _ }
  let pA : A := ⟨p,hp⟩
  let : Nonempty A := ⟨pA⟩
  let : Nonempty B := ⟨f pA⟩
  let jA := hA.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : A → K)
  let jB := hB.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : B → M)
  let c := ((jA.symm.transHomeomorph E).trans jB).transHomeomorph normalFirstHalfPlane
  refine ⟨c, ?_, ?_⟩
  · change p ∈ jA.target ∧ E (jA.symm p) ∈ jB.source
    exact ⟨⟨pA,mem_univ _,rfl⟩,mem_univ _⟩
  · intro q hq
    change q ∈ jA.target ∧ E (jA.symm q) ∈ jB.source at hq
    obtain ⟨v,_,hv⟩ := hq.1
    change v.val = q at hv
    subst q
    change (e (jA.symm v.val).val.val).2 = 0 ↔ v.val.val ∈ frontier D
    rw [hA.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv]
    exact hZ v.val v.property


/-- An open set with signed boundary charts is the interior of its closure. -/
theorem actual_domain_interior_closure_of_signed_boundary {X : Type*} [TopologicalSpace X]
    (D : Set X) (hD : IsOpen D) (hSigned : HasTopologicalSignedBoundary D) : interior (closure D) = D := by
  refine Subset.antisymm ?_ (interior_maximal subset_closure hD)
  intro q hq
  by_contra hqD
  have hQ : q ∈ frontier D := hD.frontier_eq.symm ▸ ⟨interior_subset hq,hqD⟩
  obtain ⟨e,he,hImage⟩ := hSigned q hQ
  have h : e.IsImage D (univ ×ˢ Ioi (0 : ℝ)) := by
    intro x hx
    simpa only [mem_prod, mem_univ, true_and, mem_Ioi, mem_ofPred_eq] using hImage hx
  have hs : e.IsImage (interior (closure D)) (univ ×ˢ Ioi (0 : ℝ)) := by
    simpa only [closure_prod_eq, closure_univ, closure_Ioi, interior_prod_eq,
      interior_univ, interior_Ici] using h.closure.interior
  exact hqD ((h he).mp ((hs he).mpr hq))

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (D : Set (OrbitSurface Γ))

/-- The smooth case uses the same original signed charts. -/
theorem actual_smooth_domain_interior_closure
    (hD : IsOpen D) (hSmooth : HasNativeSmoothBoundary Γ D) : interior (closure D) = D :=
  actual_domain_interior_closure_of_signed_boundary D hD (actual_smooth_domain_signed_boundary Γ D hSmooth)

private def domainHalfAtlas : Set (OpenPartialHomeomorph (closure D) (EuclideanHalfSpace 2)) :=
  {c | ∀ q ∈ c.source, (c q).val 0 = 0 ↔ q.val ∈ frontier D}

private theorem signed_domain_half_atlas_covers
    (hD : IsOpen D) (hSigned : HasTopologicalSignedBoundary D) (p : closure D) :
    ∃ c ∈ domainHalfAtlas Γ D, p ∈ c.source := by
  by_cases hp : p.val ∈ D
  · have hInt : p.val ∈ interior (closure D) :=
      (actual_domain_interior_closure_of_signed_boundary D hD hSigned).symm ▸ hp
    let e := regionInteriorHalfChart (closure D) p hInt
    refine ⟨e, ?_, regionInteriorHalfChart_mem_source _ p hInt⟩
    intro q hq
    have hNormal := regionInteriorHalfChart_normal_pos (closure D) p hInt q hq
    have hOpen := regionInteriorHalfChart_source_interior (closure D) p hInt q hq
    rw [actual_domain_interior_closure_of_signed_boundary D hD hSigned] at hOpen
    exact iff_of_false hNormal.ne' (fun hf => (hD.frontier_eq ▸ hf).2 hOpen)
  · obtain ⟨e,he,hImage⟩ :=
      hSigned p.val (hD.frontier_eq.symm ▸ ⟨p.property,hp⟩)
    have h : e.IsImage D (univ ×ˢ Ioi (0 : ℝ)) := by
      intro x hx
      simpa only [mem_prod, mem_univ, true_and, mem_Ioi, mem_ofPred_eq] using hImage hx
    obtain ⟨c,hc,hSpec⟩ := restrict_signed_domain_chart D hD e h p he
    exact ⟨c,hSpec,hc⟩

/-- A topological half-space atlas on the original domain with signed local boundary charts. -/
@[instance_reducible]
def actualSignedDomainHalfAtlas
    (hD : IsOpen D) (hSigned : HasTopologicalSignedBoundary D) :
    ChartedSpace (EuclideanHalfSpace 2) (closure D) where
  atlas := domainHalfAtlas Γ D
  chartAt p := (signed_domain_half_atlas_covers Γ D hD hSigned p).choose
  chart_mem_atlas p := (signed_domain_half_atlas_covers Γ D hD hSigned p).choose_spec.1
  mem_chart_source p := (signed_domain_half_atlas_covers Γ D hD hSigned p).choose_spec.2

/-- Its intrinsic manifold boundary is exactly the original geometric
frontier, with no added length or approximate boundary components. -/
theorem actual_manifold_boundary_of_signed_boundary
    (hD : IsOpen D) (hSigned : HasTopologicalSignedBoundary D) :
    letI := actualSignedDomainHalfAtlas Γ D hD hSigned
    IsManifold (𝓡∂ 2) 0 (closure D) ∧
      ModelWithCorners.boundary (I := 𝓡∂ 2) (closure D) = Subtype.val ⁻¹' frontier D := by
  let := actualSignedDomainHalfAtlas Γ D hD hSigned
  refine ⟨inferInstance,?_⟩
  ext p
  have h : chartAt (EuclideanHalfSpace 2) p ∈ domainHalfAtlas Γ D :=
    chart_mem_atlas _ p
  have hNormal := h p (mem_chart_source _ p)
  simpa only [ModelWithCorners.boundary, ModelWithCorners.IsBoundaryPoint,
    extChartAt_coe, Function.comp_apply, frontier_range_modelWithCornersEuclideanHalfSpace,
    modelWithCornersEuclideanHalfSpace_apply, mem_preimage, mem_ofPred_eq, eq_comm] using hNormal


/-- The actual smooth atlas is the signed atlas coming from its defining functions. -/
@[instance_reducible]
def actualSmoothDomainHalfAtlas
    (hD : IsOpen D) (hSmooth : HasNativeSmoothBoundary Γ D) :
    ChartedSpace (EuclideanHalfSpace 2) (closure D) :=
  actualSignedDomainHalfAtlas Γ D hD (actual_smooth_domain_signed_boundary Γ D hSmooth)

/-- The smooth domain has exactly its physical manifold boundary. -/
theorem actual_smooth_domain_manifold_boundary
    (hD : IsOpen D) (hSmooth : HasNativeSmoothBoundary Γ D) :
    letI := actualSmoothDomainHalfAtlas Γ D hD hSmooth
    IsManifold (𝓡∂ 2) 0 (closure D) ∧
      ModelWithCorners.boundary (I := 𝓡∂ 2) (closure D) = Subtype.val ⁻¹' frontier D :=
  actual_manifold_boundary_of_signed_boundary Γ D hD (actual_smooth_domain_signed_boundary Γ D hSmooth)

open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary

/-- Each actual original boundary component is a circle. This reads the
original compact frontier, with the true manifold boundary supplied
by its original signed charts. -/
theorem actual_precompact_domain_frontier_circles_of_signed_boundary
    (hD : IsOpen D) (hSigned : HasTopologicalSignedBoundary D)
    (hConn : IsConnected D) (hK : IsCompact (closure D)) :
    ∃ b : ℕ, Nonempty ((Σ _ : Fin b, AddCircle (1 : ℝ)) ≃ₜ frontier D) := by
  let := actualSignedDomainHalfAtlas Γ D hD hSigned
  have hBoundary := actual_manifold_boundary_of_signed_boundary Γ D hD hSigned
  let : ConnectedSpace (closure D) := isConnected_iff_connectedSpace.mp hConn.closure
  obtain ⟨p,b,⟨E⟩⟩ := OrdinaryCompactClassification.compact_subsurface_classification Γ
    (closure D) hK hBoundary.1
  let T := ModelWithCorners.boundary (I := 𝓡∂ 2) (closure D)
  have hT : T = Subtype.val ⁻¹' frontier D := hBoundary.2
  let eS : T ≃ₜ frontier D :=
    (Homeomorph.setCongr hT).trans {
      toFun := fun q => ⟨q.val.val,q.property⟩
      invFun := fun q => ⟨⟨q.val,frontier_subset_closure q.property⟩,q.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  by_cases hValid : 1 ≤ p ∨ 1 ≤ b
  · exact ⟨b, ⟨(freeSideHomeomorph p b hValid).trans
      (((orientableModelHomeomorph p b hValid).subtype
        (orientableModel_boundary p b hValid)).symm.trans
          (E.boundaryHomeomorph.symm.trans eS))⟩⟩
  · have hp : p = 0 := by omega
    have hb : b = 0 := by omega
    subst p
    subst b
    let e0 : (Σ _ : Fin 0, AddCircle (1 : ℝ)) ≃ₜ boundary 0 0 := {
      toFun := fun v => Fin.elim0 v.1
      invFun := fun v => False.elim v.property
      left_inv := fun v => Fin.elim0 v.1
      right_inv := fun v => False.elim v.property
      continuous_toFun := continuous_def.mpr fun _ _ =>
        isOpen_iff_mem_nhds.mpr fun v _ => Fin.elim0 v.1
      continuous_invFun := continuous_def.mpr fun _ _ =>
        isOpen_iff_mem_nhds.mpr fun v _ => False.elim v.property }
    exact ⟨0, ⟨e0.trans (E.boundaryHomeomorph.symm.trans eS)⟩⟩


/-- A smooth compact domain keeps the same finite-circle frontier catalogue. -/
theorem actual_precompact_smooth_domain_frontier_circles
    (hD : IsOpen D) (hSmooth : HasNativeSmoothBoundary Γ D)
    (hConn : IsConnected D) (hK : IsCompact (closure D)) :
    ∃ b : ℕ, Nonempty ((Σ _ : Fin b, AddCircle (1 : ℝ)) ≃ₜ frontier D) :=
  actual_precompact_domain_frontier_circles_of_signed_boundary Γ D hD
    (actual_smooth_domain_signed_boundary Γ D hSmooth) hConn hK

/-- The unchanged physical frontier of a compact transverse union is a
finite family of circles, including all of its transverse corners. -/
theorem actual_precompact_transverse_domain_union_frontier_circles
    (K : Set (OrbitSurface Γ)) (hD : IsOpen D) (hK : IsOpen K)
    (hDSmooth : HasNativeSmoothBoundary Γ D) (hKSmooth : HasNativeSmoothBoundary Γ K)
    (hCross : NativeBoundariesTransverse Γ D K)
    (hConn : IsConnected (D ∪ K)) (hComp : IsCompact (closure (D ∪ K))) :
    ∃ b : ℕ, Nonempty ((Σ _ : Fin b, AddCircle (1 : ℝ)) ≃ₜ frontier (D ∪ K)) :=
  actual_precompact_domain_frontier_circles_of_signed_boundary Γ (D ∪ K) (hD.union hK)
    (actual_transverse_domain_union_signed_boundary Γ D K hD hK hDSmooth hKSmooth hCross) hConn hComp

open WP.V5.Stage1.CyclicMetric

section Lift
variable [PathConnectedSpace D] (x : ℍ)

local notation "H" => componentGroup Γ D x
local notation "U" => OrbitSurface.projection H ''
  connectedComponentIn (OrbitSurface.projection Γ ⁻¹' D) x
local notation "ι" => SubgroupLoops.inclusion H Γ (componentGroup_le Γ D x)

/-- The original boundary curves lift to the actual monodromy cover by
the inverse of its genuine covering map, preserving the entire frontier. -/
def actualOriginalFrontierHomeomorph (hD : IsOpen D)
    (hx : OrbitSurface.projection Γ x ∈ D) (hK : IsCompact (closure D))
    (hNear : ∀ p ∈ frontier D, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (D ∩ V)) :
    ↥(frontier U) ≃ₜ ↥(frontier D) := by
  have hComp := actual_original_domain_lift_closure_compact Γ D x hD hx hK hNear
  let : CompactSpace ↥(frontier U) := isCompact_iff_compactSpace.mp
    (hComp.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hImage := actual_original_domain_frontier_image Γ D x hD hx hK hNear
  let f : frontier U → frontier D :=
    fun q => ⟨ι q.val,hImage ▸ mem_image_of_mem ι q.property⟩
  have hf : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    exact actual_original_domain_closure_injOn Γ D x hD hNear
      (frontier_subset_closure p.property) (frontier_subset_closure q.property) (congrArg Subtype.val he)
  have hS : Function.Surjective f := by
    intro q
    obtain ⟨p,hp,he⟩ := (hImage.symm ▸ q.property : q.val ∈ ι '' frontier U)
    exact ⟨⟨p,hp⟩,Subtype.ext he⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf,hS⟩)
    (((ι).continuous.comp continuous_subtype_val).subtype_mk _)

/-- On the same compact lift that surjects on the cover's fundamental
group, the exact old frontier is a finite family of whole circles. -/
theorem actual_lifted_domain_frontier_circles_of_signed_boundary
    (hD : IsOpen D) (hx : OrbitSurface.projection Γ x ∈ D)
    (hSigned : HasTopologicalSignedBoundary D) (hK : IsCompact (closure D))
    (hNear : ∀ p ∈ frontier D, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (D ∩ V)) :
    ∃ b : ℕ, Nonempty ((Σ _ : Fin b, AddCircle (1 : ℝ)) ≃ₜ frontier U) := by
  obtain ⟨b,⟨e⟩⟩ := actual_precompact_domain_frontier_circles_of_signed_boundary Γ D hD hSigned
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance).isConnected hK
  exact ⟨b,⟨e.trans (actualOriginalFrontierHomeomorph Γ D x hD hx hK
    hNear).symm⟩⟩

/-- On the same compact lift that surjects on the cover's fundamental
group, the exact old frontier is a finite family of whole circles. -/
theorem actual_lifted_smooth_domain_frontier_circles
    (hD : IsOpen D) (hx : OrbitSurface.projection Γ x ∈ D)
    (hSmooth : HasNativeSmoothBoundary Γ D) (hK : IsCompact (closure D)) :
    ∃ b : ℕ, Nonempty ((Σ _ : Fin b, AddCircle (1 : ℝ)) ≃ₜ frontier U) :=
  actual_lifted_domain_frontier_circles_of_signed_boundary Γ D x hD hx
    (actual_smooth_domain_signed_boundary Γ D hSmooth) hK
    (actual_smooth_domain_preconnected_boundary_slices Γ D hSmooth)

end Lift

end WP.V5.Local.ConformalWitness.AnchoredHull
