import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualMarkedIntermediateWeakLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereAreaTimeSource
import Papers.WP.Proof.Geometry.HyperbolicFundamentalDomain
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldGroup

/-! Identify the literal strict finite triangle mark with the full physical
area kernel used in the finite Brownian comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal unitInterval MatrixGroups UpperHalfPlane ProbabilityTheory

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot WP.V5.Brownian.BC.Geometry
open FiniteUniformRootMark FiniteMarkedBorel FiniteWPAreaLaw
open WP.V5.MeasuredGeometry WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Stage1.NativeQuotient WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType

private abbrev SLOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface
open WP.Geometry.HyperbolicModel.OrbitSurface

/-- The same effective holonomy lift used by finite marked WP readouts. -/
abbrev finiteStrictLift (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    SL2Lift (Deck (finiteCofiniteGroup F t).val) :=
  OpeningHead.finiteAtlasLift (F.realize t).geometry.atlas (F.realize t).geometry.holonomy

local instance finiteStrictLiftDiscrete (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    DiscreteTopology (finiteStrictLift F t).group :=
  CoherentLift.lift_discrete _ (finiteStrictLift F t)

local instance finiteStrictLiftFree (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    IsCancelSMul (finiteStrictLift F t).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree _ (finiteCofiniteGroup F t).val.property.2
  exact CoherentLift.lift_free _ (finiteStrictLift F t)

theorem finiteStrictLift_area_ne_top (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    area (finiteStrictLift F t).group univ ≠ ⊤ := by
  let Γ := finiteCofiniteGroup F t
  let l := finiteStrictLift F t
  have hArea : WP.V5.Local.Representation.area Γ.val univ = area l.group univ := by
    have h := (WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Γ.val l).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
    simpa only [preimage_univ] using h.symm
  exact hArea ▸ Γ.property.2

local instance finiteStrictLiftCusps (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    Fintype (ParabolicCuspClass (finiteStrictLift F t).group) := by
  let _ : Finite (ParabolicCuspClass (finiteStrictLift F t).group) :=
    finite_parabolicCuspClass _ (finiteStrictLift_area_ne_top F t)
  exact Fintype.ofFinite _

private theorem exists_borel_projection_section (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] :
    ∃ f : SLOrbitSurface Γ → ℍ, Measurable f ∧ ∀ x, projection Γ (f x) = x := by
  let D := fundamentalDomain Γ
  let f : D → SLOrbitSurface Γ := fun z => projection Γ z.val
  have hEmb : MeasurableEmbedding f :=
    (continuous_projection Γ).continuousOn.measurableEmbedding
      (measurable_fundamentalDomain Γ) (injOn_fundamentalDomain Γ)
  have hSurj : Function.Surjective f := by
    intro x
    have hx : x ∈ projection Γ '' D := by rw [image_fundamentalDomain]; exact mem_univ _
    obtain ⟨z,hz,rfl⟩ := hx
    exact ⟨⟨z,hz⟩,rfl⟩
  let _ : Nonempty D := (hSurj (projection Γ UpperHalfPlane.I)).nonempty
  refine ⟨fun x => (hEmb.invFun x).val,measurable_subtype_coe.comp hEmb.measurable_invFun,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := hSurj x
  exact congrArg f (hEmb.leftInverse_invFun z)

/-- The compact original trimmed sphere, with its given physical root and
distance normalization, read on the finite lifted quotient. -/
def strictFiniteTrimAt (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (s : ℝ) (hs : 0 < s) (o : SLOrbitSurface (finiteStrictLift F t).group) : CompactGHP :=
  toCompactGHP (originalSphereScaledTrimPointedMeasured (finiteStrictLift F t).group o
    (finiteStrictLift_area_ne_top F t) s hs)

theorem measurable_strictFiniteTrimAt (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (s : ℝ) (hs : 0 < s) :
    Measurable (strictFiniteTrimAt F t s hs) := by
  let Γ := finiteCofiniteGroup F t
  let l := finiteStrictLift F t
  obtain ⟨r,hr,he⟩ := exists_borel_projection_section l.group
  have h := measurable_originalSphereScaledTrimPointedMeasured (fun _ : SLOrbitSurface l.group => Γ.val)
    measurable_const (fun _ => l) r hr (fun _ => finiteStrictLift_area_ne_top F t) s hs
  have hEq : (fun x => strictFiniteTrimAt F t s hs (projection l.group (r x))) =
      strictFiniteTrimAt F t s hs := funext (fun x => congrArg (strictFiniteTrimAt F t s hs) (he x))
  exact hEq ▸ h

/-- The original developed triangle mark pushes to precisely the full
normalized area on the same coherent SL quotient. -/
theorem finite_strict_triangle_mark_lift_area (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) :
    let l := finiteStrictLift F t
    (markMeasure t.val.1).map (fun m => projection l.group (developedPoint F (insertMark t m))) =
      (area l.group univ)⁻¹ • area l.group := by
  intro l
  let R := (F.realize t).geometry
  let Γ := finiteCofiniteGroup F t
  let f (m : Mark t.val.1) := projection l.group (developedPoint F (insertMark t m))
  let g : SLOrbitSurface l.group → WP.V5.Local.Representation.OrbitSurface Γ.val := liftForward Γ.val l
  let p (m : Mark t.val.1) := R.isometry (actualAreaPoint t.val R.regular m)
  have hf : Measurable f := (measurable_projection l.group).comp
    ((measurable_developedPoint F).comp (measurable_insertMark t))
  have hg : MeasurableEmbedding g := (liftHomeomorph Γ.val l).toMeasurableEquiv.measurableEmbedding
  have hPres := WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Γ.val l
  have hSamp : Measurable (actualAreaPoint t.val R.regular) :=
    (measurable_from_prod_countable_right
      (fun v => (R.regular.pieces_continuous v).measurable)).comp
        (measurable_actualVertexPoint t.val)
  have hPoint : (markMeasure t.val.1).map p = WP.V5.Local.Representation.areaRootLaw Γ.val := by
    rw [show p = R.isometry ∘ actualAreaPoint t.val R.regular from rfl,
      ← Measure.map_map R.area_preserving.measurable hSamp,actual_uniform_area_point,R.areaRoot_pushforward]
    rfl
  have hRead : g ∘ f = p := by
    funext m
    exact (R.onPieces (indexEquiv t.val m.1) m.2.2).symm
  have hArea : area l.group univ = WP.V5.Local.Representation.area Γ.val univ := by
    have h := hPres.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
    simpa only [preimage_univ] using h
  change (markMeasure t.val.1).map f = (area l.group univ)⁻¹ • area l.group
  apply hg.map_injective
  rw [Measure.map_map hg.measurable hf,hRead,hPoint,Measure.map_smul _ hg.measurable.aemeasurable,
    hPres.map_eq,hArea]
  rfl

/-- On the same strict finite tree, the developed mark and the Dirichlet
full-area sample give exactly the same compact normalized rooted law. -/
theorem finite_strict_triangle_mark_compact_eq_area_kernel (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (s : ℝ) (hs : 0 < s) :
    let l := finiteStrictLift F t
    let read := strictFiniteTrimAt F t s hs
    (markMeasure t.val.1).map (fun m => read (projection l.group (developedPoint F (insertMark t m)))) =
      (fullAreaUpstairsKernel (finiteCofiniteGroup F t)).map (fun z => read (projection l.group z)) := by
  intro l read
  have hm : Measurable read := measurable_strictFiniteTrimAt F t s hs
  have hf : Measurable (fun m => projection l.group (developedPoint F (insertMark t m))) :=
    (measurable_projection l.group).comp ((measurable_developedPoint F).comp (measurable_insertMark t))
  change (markMeasure t.val.1).map (read ∘ fun m => projection l.group (developedPoint F (insertMark t m))) =
    (fullAreaUpstairsKernel (finiteCofiniteGroup F t)).map (read ∘ projection l.group)
  rw [← Measure.map_map hm hf, ← Measure.map_map hm (measurable_projection l.group),
    finite_strict_triangle_mark_lift_area F t,
    fullAreaUpstairsKernel_map_lift_projection (finiteCofiniteGroup F t) l]

open WP.V5.Brownian.Classical.ConditionalTransport

/-- The original finite law pulled back to its strict regular cells. -/
def strictFiniteBCTreeLaw (N : ℕ) : Measure (StrictFiniteTree 0) :=
  (fixedSizeTreeMeasure 0 N).comap Subtype.val

theorem strictFiniteBCTreeLaw_map_val (N : ℕ) (hN : 0 < N) :
    (strictFiniteBCTreeLaw N).map Subtype.val = fixedSizeTreeMeasure 0 N := by
  have hTree : ∀ᵐ t ∂fixedSizeTreeMeasure 0 N, StrictAdmissible 0 t.1 t.2 := by
    have ht : ∀ᵐ t ∂(markedCodeLaw 0 N).map forgetMark, StrictAdmissible 0 t.1 t.2 := by
      exact (ae_map_iff measurable_forgetMark.aemeasurable
        (SourceConstruction.measurableSet_finiteStrict 0)).mpr
        (GraftQuotientBallTransfer.actual_markedCodeLaw_ae_strict 0 ⟨le_rfl,Real.pi_pos⟩ N hN)
    rwa [markedCodeLaw_forget] at ht
  have hm := map_comap_subtype_coe (SourceConstruction.measurableSet_finiteStrict 0) (fixedSizeTreeMeasure 0 N)
  change (strictFiniteBCTreeLaw N).map Subtype.val = _ at hm
  exact hm.trans (Measure.restrict_eq_self_of_ae_mem hTree)

private def strictFiniteTrimUpstairs (F : ClassicalFiniteGeometrySource)
    (s : ℝ) (hs : 0 < s) (tx : StrictFiniteTree 0 × ℍ) : CompactGHP :=
  strictFiniteTrimAt F tx.1 s hs (projection (finiteStrictLift F tx.1).group tx.2)

private theorem measurable_strictFiniteTrimUpstairs (F : ClassicalFiniteGeometrySource)
    (s : ℝ) (hs : 0 < s) : Measurable (strictFiniteTrimUpstairs F s hs) :=
  measurable_originalSphereScaledTrimPointedMeasured
    (fun p : StrictFiniteTree 0 × ℍ => (finiteCofiniteGroup F p.1).val)
    (measurable_subtype_coe.comp ((measurable_finiteCofiniteGroup F).comp measurable_fst))
    (fun p => finiteStrictLift F p.1) Prod.snd measurable_snd
    (fun p => finiteStrictLift_area_ne_top F p.1) s hs

/-- Resampling the root with the actual full-area kernel leaves exactly
the normalized strict finite marked probability law used in §21.1.
The unrooted tree may be sampled jointly with any auxiliary randomness. -/
theorem finite_normalized_mark_law_of_resampled_full_area
    (F : ClassicalFiniteGeometrySource) (N : ℕ) (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (tree : Ω → StrictFiniteTree 0)
    (hTree : Measurable tree) (hTreeLaw : P.map tree = strictFiniteBCTreeLaw N)
    (R : Kernel Ω (I × ℍ)) [IsMarkovKernel R]
    (hR : ∀ w, (R w).map Prod.snd = fullAreaUpstairsKernel (finiteCofiniteGroup F (tree w))) :
    let d := ((N+1 : ℕ) : ℝ)^(1/4:ℝ)
    let hd : 0 < d := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    (P ⊗ₘ R).map (fun w : Ω × (I × ℍ) =>
      strictFiniteTrimUpstairs F d⁻¹ (inv_pos.mpr hd) (tree w.1,w.2.2)) =
      (finiteMarkedNormalizedCompactLaw F N hN).toMeasure := by
  intro d hd
  let s := d⁻¹
  have hs : 0 < s := inv_pos.mpr hd
  let read := strictFiniteTrimUpstairs F s hs
  have hRead : Measurable read := measurable_strictFiniteTrimUpstairs F s hs
  let readQ (w : Ω × (I × ℍ)) := read (tree w.1,w.2.2)
  have hReadQ : Measurable readQ := hRead.comp ((hTree.comp measurable_fst).prodMk measurable_snd.snd)
  let κ := fullAreaUpstairsKernel.comap (finiteCofiniteGroup F) (measurable_finiteCofiniteGroup F)
  let M := strictMarkedLaw N
  let f := finiteMarkedNormalizedClass F N
  have hf : Measurable f := measurable_finiteMarkedNormalizedClass F N
  change (P ⊗ₘ R).map readQ = M.map f
  ext B hB
  let E := read ⁻¹' B
  have hE : MeasurableSet E := hRead hB
  let φ (t : StrictFiniteTree 0) := κ t (Prod.mk t ⁻¹' E)
  have hφ : Measurable φ := Kernel.measurable_kernel_prodMk_left (κ := κ) hE
  have hIntegrand (w : Ω) : R w (Prod.mk w ⁻¹' (readQ ⁻¹' B)) = φ (tree w) := by
    change R w (Prod.snd ⁻¹' (Prod.mk (tree w) ⁻¹' E)) = _
    have hs' : MeasurableSet (Prod.mk (tree w) ⁻¹' E) := hE.preimage measurable_prodMk_left
    rw [← Measure.map_apply measurable_snd hs',hR]
    rfl
  rw [Measure.map_apply hReadQ hB,Measure.compProd_apply (hReadQ hB)]
  simp_rw [hIntegrand]
  change ∫⁻ w, φ (tree w) ∂P = _
  rw [← lintegral_map hφ hTree,hTreeLaw,Measure.map_apply hf hB]
  let C : Set StrictMarkedCode := f ⁻¹' B
  have hC : MeasurableSet C := hf hB
  let D : Set MarkedCode := Subtype.val '' C
  have hSub : MeasurableEmbedding (Subtype.val : StrictMarkedCode → MarkedCode) :=
    MeasurableEmbedding.subtype_coe measurableSet_strictMarkedCode
  have hD : MeasurableSet D := hSub.measurableSet_image.mpr hC
  have hComap : ((markedCodeLaw 0 N).comap (Subtype.val : StrictMarkedCode → MarkedCode)) C =
      markedCodeLaw 0 N D := hSub.comap_apply _ _
  change ∫⁻ t, φ t ∂(strictFiniteBCTreeLaw N) = ((markedCodeLaw 0 N).comap Subtype.val) C
  rw [hComap,markedCodeLaw,
    Measure.bind_apply hD measurable_attachMark.aemeasurable,
    ← strictFiniteBCTreeLaw_map_val N hN]
  have hΨ : Measurable (fun t : FiniteTree => attachMark t D) :=
    (Measure.measurable_coe hD).comp measurable_attachMark
  rw [lintegral_map hΨ measurable_subtype_coe]
  apply lintegral_congr
  intro t
  let get (m : Mark t.val.1) : MarkedCode := (insertMark t m).val
  have hGet : Measurable get := measurable_subtype_coe.comp (measurable_insertMark t)
  have hReadT : Measurable (fun z : ℍ => read (t,z)) :=
    hRead.comp (measurable_const.prodMk measurable_id)
  have hp : φ t = ((fullAreaUpstairsKernel (finiteCofiniteGroup F t)).map
      (fun z => read (t,z))) B := by
    rw [Measure.map_apply hReadT hB]
    rfl
  have hSwap : (markMeasure t.val.1).map (f ∘ insertMark t) =
      (fullAreaUpstairsKernel (finiteCofiniteGroup F t)).map (fun z => read (t,z)) :=
    finite_strict_triangle_mark_compact_eq_area_kernel F t s hs
  rw [hp,← hSwap]
  change ((markMeasure t.val.1).map (f ∘ insertMark t)) B =
    ((markMeasure t.val.1).map get) D
  rw [Measure.map_apply (hf.comp (measurable_insertMark t)) hB,Measure.map_apply hGet hD]
  change (markMeasure t.val.1) ((insertMark t) ⁻¹' C) =
    (markMeasure t.val.1) ((Subtype.val ∘ insertMark t) ⁻¹' (Subtype.val '' C))
  rw [Set.preimage_comp,Set.preimage_image_eq _ Subtype.val_injective]

end WP.V5.Brownian.BC.WPQStarClassCoupling
