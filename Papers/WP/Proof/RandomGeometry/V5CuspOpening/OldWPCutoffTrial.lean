import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPCutoffEnergy
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPLeafFrame
import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixCoupling.Carrier
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.FullSupport

/-! The Borel graph of the original N.1 trial at the distinguished old
cusp. This is a relation between measured finite codes and actual
continuous functions on their common developed upper plane. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.CoherentLift
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.CodeCoordinates
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspAngularNorm

/-- Exact N.1 feasibility for a specified lift in the normalized old
tree chart. The root translation, all deck words and physical Dirichlet
cell are determined by that same code. -/
def oldTreeRootCutoffTrials (M : NNReal) (a E : ℝ≥0∞) :
    Set (StrictFiniteTree 0 × C(ℍ,ℝ)) :=
  {p | LipschitzWith M p.2 ∧ (∀ z, p.2 z ∈ Icc (0:ℝ) 1) ∧
    (∀ (w : FreeGroup ℕ) (z : ℍ),
      p.2 (FreeGroup.lift (generatorTable (.inl p.1.val)) w • z) = p.2 z) ∧
    (∀ z : ℍ, dist z (leafTranslation • z) < 2*normInnerCut → p.2 z = 1) ∧
    oldTreeTrialSupportArea UpperHalfPlane.I p ≤ a ∧
    oldTreeTrialEnergy UpperHalfPlane.I p ≤ E}

theorem measurableSet_old_tree_root_cutoff_trials (M : NNReal) (a E : ℝ≥0∞) :
    let _ : MeasurableSpace C(ℍ,ℝ) := borel _
    MeasurableSet (oldTreeRootCutoffTrials M a E) := by
  let _ : MeasurableSpace C(ℍ,ℝ) := borel _
  let _ : BorelSpace C(ℍ,ℝ) := ⟨rfl⟩
  let X := StrictFiniteTree 0 × C(ℍ,ℝ)
  have hLip : IsClosed {f : C(ℍ,ℝ) | LipschitzWith M f} := by
    rw [show {f : C(ℍ,ℝ) | LipschitzWith M f} =
        ⋂ z : ℍ, ⋂ w : ℍ, {f | dist (f z) (f w) ≤ (M:ℝ)*dist z w} by
      ext f
      simp only [mem_ofPred_eq,mem_iInter]
      exact ⟨fun hf => hf.dist_le_mul,LipschitzWith.of_dist_le_mul⟩]
    exact isClosed_iInter (fun z => isClosed_iInter (fun w =>
      isClosed_le ((continuous_eval_const z).dist (continuous_eval_const w)) continuous_const))
  have hRange : IsClosed {f : C(ℍ,ℝ) | ∀ z, f z ∈ Icc (0:ℝ) 1} := by
    rw [show {f : C(ℍ,ℝ) | ∀ z, f z ∈ Icc (0:ℝ) 1} =
        ⋂ z : ℍ, (fun f : C(ℍ,ℝ) => f z) ⁻¹' Icc (0:ℝ) 1 by ext f; simp]
    exact isClosed_iInter (fun z => isClosed_Icc.preimage (continuous_eval_const z))
  have hPlateau : IsClosed {f : C(ℍ,ℝ) |
      ∀ z : ℍ, dist z (leafTranslation • z) < 2*normInnerCut → f z = 1} := by
    let Y := {z : ℍ | dist z (leafTranslation • z) < 2*normInnerCut}
    rw [show {f : C(ℍ,ℝ) | ∀ z : ℍ, dist z (leafTranslation • z) < 2*normInnerCut → f z = 1} =
        ⋂ z : Y, {f | f z.val = 1} by ext f; simp [Y]]
    exact isClosed_iInter (fun z => isClosed_eq (continuous_eval_const z.val) continuous_const)
  obtain ⟨S,hS,hDense⟩ := TopologicalSpace.exists_countable_dense ℍ
  let _ : Countable S := hS.to_subtype
  have hInvar : MeasurableSet {p : X | ∀ (w : FreeGroup ℕ) (z : ℍ),
      p.2 (FreeGroup.lift (generatorTable (.inl p.1.val)) w • z) = p.2 z} := by
    rw [show {p : X | ∀ (w : FreeGroup ℕ) (z : ℍ),
        p.2 (FreeGroup.lift (generatorTable (.inl p.1.val)) w • z) = p.2 z} =
        ⋂ w : FreeGroup ℕ, ⋂ z : S,
          {p : X | p.2 (FreeGroup.lift (generatorTable (.inl p.1.val)) w • z.val) = p.2 z.val} by
      ext p
      simp only [mem_ofPred_eq,mem_iInter,Subtype.forall]
      refine ⟨fun hp w z _ => hp w z,fun hp w z => ?_⟩
      let g := FreeGroup.lift (generatorTable (.inl p.1.val)) w
      have he : EqOn (fun z => p.2 (g • z)) p.2 S := hp w
      exact (he.closure (p.2.continuous.comp (continuous_const_smul g)) p.2.continuous)
        (hDense z)]
    apply MeasurableSet.iInter
    intro w
    apply MeasurableSet.iInter
    intro z
    apply measurableSet_eq_fun
    · exact continuous_eval.measurable.comp (measurable_snd.prodMk
        (((measurable_old_tree_word w).comp measurable_fst).smul measurable_const))
    · exact (continuous_eval_const z.val).measurable.comp measurable_snd
  exact (hLip.measurableSet.preimage measurable_snd).inter
    ((hRange.measurableSet.preimage measurable_snd).inter
      (hInvar.inter ((hPlateau.measurableSet.preimage measurable_snd).inter
        ((measurableSet_le (measurable_old_tree_trial_support_area UpperHalfPlane.I) measurable_const).inter
          (measurableSet_le (measurable_old_tree_trial_energy UpperHalfPlane.I) measurable_const)))))

/-- A feasible coded trial is exactly the original N.1 cutoff on the
old represented quotient at its literal marked cusp zero. Conversely its
lift gives one trial in the same Borel graph. -/
theorem old_tree_root_cutoff_iff_exists_trial (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (M : NNReal) (a E : ℝ≥0∞) :
    let R := F.realize t
    let C := R.cusps
    letI := C.discrete
    letI := C.free
    HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels 0)) M a E ↔
      ∃ f : C(ℍ,ℝ), (t,f) ∈ oldTreeRootCutoffTrials M a E := by
  let R := F.realize t
  let G := actualGroup R.geometry.atlas R.geometry.holonomy
  let C := R.cusps
  let l := C.lift
  let Γ := l.group
  let _ := C.discrete
  let _ := C.free
  let γ := C.atlas.generator (C.labels 0)
  change HasOriginalCuspCutoff Γ γ M a E ↔ ∃ f : C(ℍ,ℝ), (t,f) ∈ oldTreeRootCutoffTrials M a E
  have hγ : (l.equivalence γ : PSL2) = leafTranslation := by
    rw [←C.generator_eq 0]
    have hLeaf := R.leaf_generator 0
    change (C.peripheral.generator 0 : PSL2) = _ at hLeaf
    rw [hLeaf,R.rootLabel,foldGenerator,R.geometry.atlas.root_chart,one_mul,inv_one,mul_one]
  have hPar (z : ℍ) : (γ : SL(2,ℝ)) • z = leafTranslation • z := by
    rw [←lift_action _ l γ,hγ]
  have hWords : (FreeGroup.lift (generatorTable (.inl t.val))).range = G.val.group := by
    change _ = holonomyGroup R.geometry.atlas
    rw [FreeGroup.range_lift_eq_closure,actual_holonomyGroup_eq_table R.geometry.atlas]
  have hWordLift (w : FreeGroup ℕ) :
      ∃ b : Γ, ∀ z : ℍ, FreeGroup.lift (generatorTable (.inl t.val)) w • z = b • z := by
    have hw : FreeGroup.lift (generatorTable (.inl t.val)) w ∈ G.val.group := by
      rw [←hWords]
      exact ⟨w,rfl⟩
    let b₀ : Deck G := ⟨_,hw⟩
    let b := l.equivalence.symm b₀
    refine ⟨b,fun z => ?_⟩
    have he := lift_action _ l b z
    change (l.equivalence (l.equivalence.symm b₀) : PSL2) • z = (b : SL(2,ℝ)) • z at he
    rw [l.equivalence.apply_symm_apply] at he
    exact he
  have hLiftWord (b : Γ) :
      ∃ w : FreeGroup ℕ, ∀ z : ℍ, FreeGroup.lift (generatorTable (.inl t.val)) w • z = b • z := by
    have hb : (l.equivalence b : PSL2) ∈ (FreeGroup.lift (generatorTable (.inl t.val))).range :=
      hWords.symm ▸ (l.equivalence b).property
    obtain ⟨w,hw⟩ := hb
    exact ⟨w,fun z => (congrArg (fun g : PSL2 => g • z) hw).trans (lift_action _ l b z)⟩
  constructor
  · rintro ⟨φ,hLip,hIn,hOne,hA,hE⟩
    let f : C(ℍ,ℝ) := ⟨φ ∘ OrbitSurface.projection Γ,
      hLip.continuous.comp (OrbitSurface.continuous_projection Γ)⟩
    have hf (z : ℍ) : f z = φ (OrbitSurface.projection Γ z) := rfl
    refine ⟨f,?_,fun z => hIn _,?_,?_,?_,?_⟩
    · apply LipschitzWith.of_dist_le_mul
      intro z w
      rw [hf,hf]
      exact (hLip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        (OrbitSurface.dist_projection_le Γ z w) M.2)
    · intro w z
      obtain ⟨b,hb⟩ := hWordLift w
      rw [hb,hf,hf,OrbitSurface.projection_smul]
    · intro z hz
      rw [hf]
      apply hOne
      refine subset_closure ⟨z,?_,rfl⟩
      change dist z ((γ : SL(2,ℝ)) • z) < _
      rwa [hPar]
    · exact (old_tree_trial_support_area_readout F t UpperHalfPlane.I ⟨φ,hLip.continuous⟩).trans_le hA
    · exact (old_tree_trial_energy_readout F t UpperHalfPlane.I φ M hLip).trans_le hE
  · rintro ⟨f,hLip,hIn,hInv,hOne,hA,hE⟩
    have hInvariant (b : Γ) (z : ℍ) : f (b • z) = f z := by
      obtain ⟨w,hw⟩ := hLiftWord b
      rw [←hw]
      exact hInv w z
    let φ := OrbitSurface.descend Γ f hInvariant
    have hφ (z : ℍ) : φ (OrbitSurface.projection Γ z) = f z :=
      OrbitSurface.descend_projection Γ f hInvariant z
    have hφLip : LipschitzWith M φ := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ u
      obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective Γ v
      obtain ⟨b,hb⟩ := OrbitSurface.exists_dist_projection_eq Γ z w
      rw [hφ,hφ,hb,←hInvariant b w]
      exact hLip.dist_le_mul _ _
    let ψ : C(OrbitSurface Γ,ℝ) := ⟨φ,hφLip.continuous⟩
    have hEq : ψ.comp ⟨OrbitSurface.projection Γ,OrbitSurface.continuous_projection Γ⟩ = f :=
      ContinuousMap.ext hφ
    refine ⟨φ,hφLip,?_,?_,?_,?_⟩
    · intro q
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
      rw [hφ]
      exact hIn z
    · have h : EqOn φ 1 (cuspRegion Γ normInnerCut γ) := by
        rintro _ ⟨z,hz,rfl⟩
        rw [hφ]
        apply hOne
        change dist z ((γ : SL(2,ℝ)) • z) < _ at hz
        rwa [hPar] at hz
      exact h.closure hφLip.continuous continuous_const
    · change (OrbitSurface.area Γ) (Function.support ψ) ≤ a
      rw [←old_tree_trial_support_area_readout F t UpperHalfPlane.I ψ,hEq]
      exact hA
    · rw [←old_tree_trial_energy_readout F t UpperHalfPlane.I φ M hφLip]
      change oldTreeTrialEnergy UpperHalfPlane.I
        (t,ψ.comp ⟨OrbitSurface.projection Γ,OrbitSurface.continuous_projection Γ⟩) ≤ E
      rwa [hEq]

/-- The exact success event on the old angular code. It is the
projection of the proved Borel trial relation along the function coordinate. -/
def oldTreeRootCutoffSuccess (M : NNReal) (a E : ℝ≥0∞) : Set FiniteTree :=
  (fun p : StrictFiniteTree 0 × C(ℍ,ℝ) => p.1.val) '' oldTreeRootCutoffTrials M a E

theorem analyticSet_old_tree_root_cutoff_success (M : NNReal) (a E : ℝ≥0∞) :
    AnalyticSet (oldTreeRootCutoffSuccess M a E) := by
  let _ : MeasurableSpace C(ℍ,ℝ) := borel _
  let _ : BorelSpace C(ℍ,ℝ) := ⟨rfl⟩
  let i : StrictFiniteTree 0 × C(ℍ,ℝ) → FiniteTree × C(ℍ,ℝ) :=
    fun p => (p.1.val,p.2)
  have hStrict : MeasurableSet {t : FiniteTree | StrictAdmissible 0 t.1 t.2} :=
    WP.V5.Brownian.BC.SourceConstruction.measurableSet_finiteStrict 0
  have hEmb : MeasurableEmbedding i :=
    (MeasurableEmbedding.subtype_coe hStrict).prodMap MeasurableEmbedding.id
  have hB : MeasurableSet (i '' oldTreeRootCutoffTrials M a E) :=
    hEmb.measurableSet_image.mpr (measurableSet_old_tree_root_cutoff_trials M a E)
  have hAnalytic := hB.analyticSet.image_of_continuousOn continuous_fst.continuousOn
  rw [Set.image_image] at hAnalytic
  exact hAnalytic

section OriginalWP

universe u v w

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N+2)} {W : ClassicalWPTypeSource B 0 (N+2) hs}
  {F : ClassicalFiniteGeometrySource}

/-- Exact old-root feasibility descends to the original WP law with the
same cutoff budgets, including the labels and the full closed cusp tail. -/
theorem old_wp_root_cutoff_success_readout_ae
    (D : ClassicalFiniteWPDictionary B N hs W F) (M : NNReal) (a E : ℝ≥0∞) :
    ∀ᵐ X ∂wpProbability G 0 (N+2),
      let C := W.sourceCusps X
      let _ := C.discrete
      let _ := C.free
      HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels 0)) M a E ↔
        (D.encode X).1 ∈ oldTreeRootCutoffSuccess M a E := by
  filter_upwards [old_wp_original_cusp_cutoff_matches_tree_ae D] with X hX
  obtain ⟨ht,hN,hX⟩ := hX
  let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
  let R := F.realize t
  let C := W.sourceCusps X
  let _ := C.discrete
  let _ := C.free
  let _ := R.cusps.discrete
  let _ := R.cusps.free
  have hZero : Fin.cast (congrArg (fun n => n+2) hN.symm) (labelMap N (D.encode X).2 0) =
      (0 : Fin ((D.encode X).1.1.numLeaves+2)) := by
    apply Fin.ext
    simp [labelMap]
  have hCode := hX 0 M a E
  dsimp only at hCode
  rw [hZero] at hCode
  refine hCode.trans ((old_tree_root_cutoff_iff_exists_trial F t M a E).trans ?_)
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨(t,f),hf,rfl⟩
  · rintro ⟨⟨t',f⟩,hf,he⟩
    have hEq : t' = t := Subtype.ext he
    subst t'
    exact ⟨f,hf⟩

/-- Completion measurability on the literal angular code gives a Borel
old rejection on the original WP law, preserving the exact failure
mass. This needs no jointly measurable selection of a cutoff. -/
theorem old_wp_root_cutoff_borel_rejection (D : ClassicalFiniteWPDictionary B N hs W F)
    (M : NNReal) (a E : ℝ≥0∞)
    (hCode : NullMeasurableSet (oldTreeRootCutoffSuccess M a E) (fixedSizeTreeMeasure 0 N)) :
    let μ := wpProbability G 0 (N+2)
    let Bad := {X |
      let C := W.sourceCusps X
      let _ := C.discrete
      let _ := C.free
      ¬HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels 0)) M a E}
    ∃ B : Set (G.Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧ Bad ⊆ B ∧
      μ B = (fixedSizeTreeMeasure 0 N) (oldTreeRootCutoffSuccess M a E)ᶜ := by
  let μ := wpProbability G 0 (N+2)
  let Bad := {X |
    let C := W.sourceCusps X
    let _ := C.discrete
    let _ := C.free
    ¬HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels 0)) M a E}
  let code := fun X => (D.encode X).1
  let S := (oldTreeRootCutoffSuccess M a E)ᶜ
  have hMap : μ.map code = fixedSizeTreeMeasure 0 N := D.normalized_tree_law
  have hMeas : Measurable code := measurable_fst.comp D.measurable_encode
  have hS : NullMeasurableSet S (μ.map code) := hMap.symm ▸ hCode.compl
  have hAE : Bad =ᵐ[μ] code ⁻¹' S := by
    filter_upwards [old_wp_root_cutoff_success_readout_ae D M a E] with X hX
    exact propext hX.not
  let BorelBad := toMeasurable μ Bad
  refine ⟨BorelBad,measurableSet_toMeasurable _ _,subset_toMeasurable _ _,?_⟩
  calc
    μ BorelBad = μ Bad := measure_toMeasurable _
    _ = μ (code ⁻¹' S) := measure_congr hAE
    _ = (μ.map code) S := (Measure.map_apply₀ hMeas.aemeasurable hS).symm
    _ = _ := congrArg (fun ν => ν S) hMap

end OriginalWP

end WP.V5.CuspOpening
