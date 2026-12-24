import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.FiniteWPLaw
import Papers.WP.Proof.Geometry.CuspOpeningOldCuspStrip
import Papers.WP.Proof.Geometry.CuspOpeningCutoffConjugacy
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Factor
import Papers.WP.Proof.Spectral.CriticalMatching.ReferenceCutModel.LiftedConjugacy
import Papers.WP.Proof.Local.IntrinsicLift.CoreGroups

/-! The original named cusp on the old WP sample and the period-one
leaf in the actual finite tree use a single frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
universe u v w

namespace WP.V5.CuspOpening
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N+2)} {W : ClassicalWPTypeSource B 0 (N+2) hs}
  {F : ClassicalFiniteGeometrySource}

private theorem finite_opening_root_generator {t : FiniteTree} (R : FiniteRealization t) :
    (R.cusps.peripheral.generator 0 : PSL2) =
      (QuotientGroup.mk (openingMatrix 0) : PSL2) := by
  have hLeaf := R.leaf_generator 0
  change ((R.cusps.peripheral.generator 0) : PSL2) = _ at hLeaf
  rw [hLeaf,R.rootLabel,foldGenerator,R.geometry.atlas.root_chart,
    one_mul,inv_one,mul_one,leafTranslation,opening_matrix_zero_unipotent]
  rfl

/-- After a deck translate of the finite WP dictionary frame, its
old distinguished cusp generator is the literal unit translation of
the normalized opening leaf. The complete old group is transported
by that same frame. -/
theorem old_wp_opening_leaf_period_one_ae (D : ClassicalFiniteWPDictionary B N hs W F) :
    ∀ᵐ X ∂wpProbability G 0 (N+2),
      ∃ ht : Common.StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
        ∃ C : PSL2,
          (Deck (B.group 0 (N+2) hs X)).map (MulAut.conj C).toMonoidHom =
            holonomyGroup (F.realize ⟨(D.encode X).1, ht⟩).geometry.atlas ∧
          C * (((W.sourceCusps X).peripheral.generator 0) : PSL2) * C⁻¹ =
            (QuotientGroup.mk (openingMatrix 0) : PSL2) := by
  have hAE := D.geometry_ae
  change ∀ᵐ X ∂((G.wpMeasure 0 (N+2) (fun _ => 0) univ)⁻¹ •
    G.wpMeasure 0 (N+2) (fun _ => 0)), _
  apply Measure.ae_smul_measure
  filter_upwards [hAE] with X hX
  obtain ⟨ht,hN,a,hG,hP⟩ := hX
  let R := F.realize ⟨(D.encode X).1, ht⟩
  let Λ := holonomyGroup R.geometry.atlas
  obtain ⟨b,hb,hbP⟩ := hP 0
  have hZero : Fin.cast (congrArg (fun n => n+2) hN.symm) (labelMap N (D.encode X).2 0) =
      (0 : Fin ((D.encode X).1.1.numLeaves+2)) := by
    apply Fin.ext
    simp [labelMap]
  have hGenerator := finite_opening_root_generator R
  let C := b⁻¹*a
  have hC (x : PSL2) : x ∈ Deck (B.group 0 (N+2) hs X) ↔ C*x*C⁻¹ ∈ Λ := by
    have hR : C*x*C⁻¹ = b⁻¹*(a*x*a⁻¹)*b := by dsimp only [C]; group
    rw [hR]
    refine (hG x).trans ⟨?_,?_⟩
    · intro hx
      exact Λ.mul_mem (Λ.mul_mem (Λ.inv_mem hb) hx) hb
    · intro hx
      have h' := Λ.mul_mem (Λ.mul_mem hb hx) (Λ.inv_mem hb)
      convert h' using 1
      group
  refine ⟨ht,C,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (hC z).mp hz
    · intro hx
      have hInv : C*(C⁻¹*x*C)*C⁻¹ = x := by group
      have hz : C*(C⁻¹*x*C)*C⁻¹ ∈ Λ := by rw [hInv]; exact hx
      exact ⟨C⁻¹*x*C,(hC _).mpr hz,hInv⟩
  · have hx : a * (((W.sourceCusps X).peripheral.generator 0) : PSL2) * a⁻¹ =
        b * (((R.cusps.peripheral.generator 0) : PSL2)) * b⁻¹ := by
      simpa only [hZero] using hbP
    calc
      _ = b⁻¹*(a * (((W.sourceCusps X).peripheral.generator 0) : PSL2) * a⁻¹)*b := by
        dsimp only [C]
        group
      _ = ((R.cusps.peripheral.generator 0) : PSL2) := by rw [hx]; group
      _ = _ := hGenerator


open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.ReferenceCutModel
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative

private theorem old_opening_locallyLipschitz_lift
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    (φ : WP.Geometry.HyperbolicModel.OrbitSurface Γ → ℝ) {M : NNReal}
    (hφ : LipschitzWith M φ) :
    LocallyLipschitzOn upperPlane (originalRealLift Γ φ) := by
  intro p hp
  let a := p.2/2
  have ha : 0 < a := half_pos hp
  obtain ⟨K,hK⟩ := old_opening_plane_lift_lipschitzOn_above Γ hφ ha
  refine ⟨K,{q | a < q.2},?_,hK.mono (fun q hq => show a ≤ q.2 from (show a < q.2 from hq).le)⟩
  have hOpen : IsOpen {q : Plane | a < q.2} := isOpen_lt continuous_const continuous_snd
  have hp' : p ∈ {q : Plane | a < q.2} := half_lt_self (show 0 < p.2 from hp)
  exact nhdsWithin_le_nhds (hOpen.mem_nhds hp')

open WP.Geometry.HyperbolicModel in
theorem conjugate_original_lipschitz_cutoff
    (Γ Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
      [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (e : OrbitSurface Γ ≃ₜ OrbitSurface Δ) (A₀ : SL(2,ℝ))
    (hProj : ∀ z : ℍ, e (OrbitSurface.projection Γ z) = OrbitSurface.projection Δ (A₀ • z))
    (hIso : Isometry e)
    (hMP : MeasurePreserving e (OrbitSurface.area Γ) (OrbitSurface.area Δ))
    (φ : OrbitSurface Γ → ℝ) {M : NNReal} (hφ : LipschitzWith M φ) :
    let ψ := φ ∘ e.symm
    LipschitzWith M ψ ∧ range ψ = range φ ∧
      weakEnergy Δ (fun q => (ψ q:ℂ)) = weakEnergy Γ (fun q => (φ q:ℂ)) ∧
      OrbitSurface.area Δ (Function.support ψ) = OrbitSurface.area Γ (Function.support φ) := by
  let ψ := φ ∘ e.symm
  have hEnergy := (opening_cutoff_conjugate_energy Γ Δ e A₀ hProj φ
    (old_opening_locallyLipschitz_lift Γ φ hφ)).2
  have hInvIso : Isometry e.symm := by
    intro x y
    rw [←hIso.edist_eq, e.apply_symm_apply, e.apply_symm_apply]
  have hS : MeasurableSet (Function.support ψ) :=
    (measurableSet_eq_fun (hφ.continuous.comp e.symm.continuous).measurable measurable_const).compl
  have hEq : e ⁻¹' Function.support ψ = Function.support φ := by
    ext q
    simp [ψ,Function.mem_support]
  refine ⟨by simpa only [mul_one] using hφ.comp hInvIso.lipschitzWith,
    e.symm.surjective.range_comp φ,hEnergy,?_⟩
  rw [←hMP.measure_preimage hS.nullMeasurableSet,hEq]

open WP.Geometry.HyperbolicModel in
/-- On the original zero-boundary WP sample, transfer any N.1 cutoff at
cusp zero to the normalized old tile of its very own tree. The transported
cutoff keeps its hyperbolic Lipschitz constant, energy and support area.
The actual coherent lift may use either matrix sign at that cusp. -/
theorem old_wp_opening_cutoff_transport_ae (D : ClassicalFiniteWPDictionary B N hs W F) :
    ∀ᵐ X ∂wpProbability G 0 (N+2),
      ∃ ht : Common.StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
      let R := F.realize ⟨(D.encode X).1, ht⟩
      let C := W.sourceCusps X
      let Γ := C.lift.group
      let Δ := R.cusps.lift.group
      letI := C.discrete
      letI := C.free
      letI := R.cusps.discrete
      letI := R.cusps.free
      ∃ A₀ : SL(2,ℝ),
      (∀ z : ℍ, OrbitSurface.projection Δ (openingMatrix 0 • z) =
        OrbitSurface.projection Δ z) ∧
      ∀ (φ : OrbitSurface Γ → ℝ) (M : NNReal), LipschitzWith M φ →
        EqOn φ 1 (cuspRegion Γ normInnerCut (C.atlas.generator (C.labels 0))) →
        ∃ ψ : OrbitSurface Δ → ℝ,
          LipschitzWith M ψ ∧ range ψ = range φ ∧
          (∀ z : ℍ, ψ (OrbitSurface.projection Δ (A₀ • z)) = φ (OrbitSurface.projection Γ z)) ∧
          weakEnergy Δ (fun q => (ψ q:ℂ)) = weakEnergy Γ (fun q => (φ q:ℂ)) ∧
          OrbitSurface.area Δ (Function.support ψ) = OrbitSurface.area Γ (Function.support φ) ∧
          ∀ (H : ℝ), 0 ≤ H → ∀ y ≥ H+2+1/capCircumference, ∀ (hy : 0 < y) (x : ℝ),
            ψ (OrbitSurface.projection Δ (openingRailPoint x y hy)) = 1 := by
  filter_upwards [old_wp_opening_leaf_period_one_ae D] with X hX
  obtain ⟨ht,P₀,hGroup,hGenerator⟩ := hX
  refine ⟨ht,?_⟩
  let R := F.realize ⟨(D.encode X).1, ht⟩
  let C := W.sourceCusps X
  let Γ := C.lift.group
  let Δ := R.cusps.lift.group
  let _ := C.discrete
  let _ := C.free
  let _ := R.cusps.discrete
  let _ := R.cusps.free
  let Λ := actualGroup R.geometry.atlas R.geometry.holonomy
  let e := completeLiftedConjugacy (B.group 0 (N+2) hs X) Λ C.lift R.cusps.lift P₀ hGroup
  obtain ⟨A₀,rfl⟩ := QuotientGroup.mk_surjective P₀
  let γ := C.atlas.generator (C.labels 0)
  let δ := R.cusps.atlas.generator (R.cusps.labels 0)
  have hγ : (QuotientGroup.mk (γ : SL(2,ℝ)) : PSL2) = (C.peripheral.generator 0 : PSL2) :=
    (C.lift.projects γ).trans (C.generator_eq 0).symm
  have hδ : (QuotientGroup.mk (δ : SL(2,ℝ)) : PSL2) =
      (QuotientGroup.mk (openingMatrix 0) : PSL2) :=
    (R.cusps.lift.projects δ).trans
      ((R.cusps.generator_eq 0).symm.trans (finite_opening_root_generator R))
  have hAct (z : ℍ) : (δ : SL(2,ℝ)) • z = openingMatrix 0 • z :=
    congrArg (fun a : PSL2 => a • z) hδ
  have hMove (z : ℍ) : (δ : SL(2,ℝ)) • (A₀ • z) = A₀ • ((γ : SL(2,ℝ)) • z) := by
    let T : PSL2 := QuotientGroup.mk A₀
    change (QuotientGroup.mk (δ : SL(2,ℝ)) : PSL2) • (T • z) =
      T • ((QuotientGroup.mk (γ : SL(2,ℝ)) : PSL2) • z)
    have hMul : (QuotientGroup.mk (openingMatrix 0) : PSL2) * T =
        T * (C.peripheral.generator 0 : PSL2) := by
      rw [←hGenerator,mul_assoc,inv_mul_cancel,mul_one]
    rw [hδ,hγ,←mul_smul,←mul_smul,hMul]
  have hDistance (z : ℍ) : dist (A₀ • z) ((δ : SL(2,ℝ)) • (A₀ • z)) =
      dist z ((γ : SL(2,ℝ)) • z) := by
    rw [hMove]
    exact (isometry_smul ℍ A₀).dist_eq _ _
  have hProj (z : ℍ) : e (OrbitSurface.projection Γ z) = OrbitSurface.projection Δ (A₀ • z) :=
    completeLiftedConjugacy_projection _ _ _ _ _ hGroup z
  refine ⟨A₀,fun z => ?_,?_⟩
  · rw [←hAct]
    exact OrbitSurface.projection_smul Δ δ z
  intro φ M hφ hOne
  let ψ := φ ∘ e.symm
  have hIso : Isometry e := completeLiftedConjugacy_isometry _ _ _ _ _ hGroup
  have hMP := completeLiftedConjugacy_measurePreserving
    (B.group 0 (N+2) hs X) Λ C.lift R.cusps.lift (QuotientGroup.mk A₀) hGroup
  obtain ⟨hLip,hRange,hEnergy,hSupport⟩ := conjugate_original_lipschitz_cutoff Γ Δ e A₀ hProj hIso hMP φ hφ
  have hEval (z : ℍ) : ψ (OrbitSurface.projection Δ (A₀ • z)) = φ (OrbitSurface.projection Γ z) := by
    rw [←hProj]
    exact congrArg φ (e.symm_apply_apply _)
  refine ⟨ψ,hLip,hRange,hEval,hEnergy,hSupport,?_⟩
  intro H hH y hy hy₀ x
  let z := openingRailPoint x y hy₀
  have hz' : dist z ((δ : SL(2,ℝ)) • z) < 2*normInnerCut := by
    have hb : Real.arsinh (capCircumference/2) = normInnerCut := by
      rw [show capCircumference/2 = Real.sinh normInnerCut by unfold capCircumference; ring,
        Real.arsinh_sinh]
    rw [←hb]
    exact (opening_old_cusp_displacement_iff_height Δ δ hAct capCircumference_pos z).mpr
      (show 1/capCircumference < y by linarith only [hy,hH])
  have hOld : OrbitSurface.projection Γ (A₀⁻¹ • z) ∈ cuspRegion Γ normInnerCut γ := by
    refine ⟨A₀⁻¹ • z,?_,rfl⟩
    change dist (A₀⁻¹ • z) ((γ : SL(2,ℝ)) • (A₀⁻¹ • z)) < 2*normInnerCut
    rw [←hDistance,smul_inv_smul]
    exact hz'
  have hTrans := hEval (A₀⁻¹ • z)
  rw [smul_inv_smul] at hTrans
  exact hTrans.trans (hOne hOld)

section IntrinsicOldCutoff

open WP.Geometry.HyperbolicModel WP.V5.Spectral.QuotientConjugacyProof

/-- The intrinsic old labelled cutoff event used in (N.1) and (N.2). The
support and energy are the old native hyperbolic quantities, and the whole
closed labelled tail uses the fixed regularization circumference. -/
def HasOriginalCuspCutoff (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (M : NNReal) (a e : ℝ≥0∞) : Prop :=
  ∃ φ : OrbitSurface Γ → ℝ,
    LipschitzWith M φ ∧ (∀ q, φ q ∈ Icc (0:ℝ) 1) ∧
    EqOn φ 1 (closure (cuspRegion Γ normInnerCut γ)) ∧
    (OrbitSurface.area Γ) (Function.support φ) ≤ a ∧ weakEnergy Γ (fun q => (φ q:ℂ)) ≤ e

variable (Γ Λ : SurfaceGroup) (lΓ : SL2Lift (Deck Γ)) (lΛ : SL2Lift (Deck Λ))
  [DiscreteTopology lΓ.group] [IsCancelSMul lΓ.group ℍ]
  [DiscreteTopology lΛ.group] [IsCancelSMul lΛ.group ℍ]

private theorem original_cusp_cutoff_of_conjugate_lift
    (C₀ : PSL2) (hGroup : Γ.val.group.map (MulAut.conj C₀).toMonoidHom = Λ.val.group)
    (γ : lΓ.group) (δ : lΛ.group)
    (hPeriod : C₀ * (QuotientGroup.mk (γ : SL(2,ℝ)) : PSL2) * C₀⁻¹ =
      (QuotientGroup.mk (δ : SL(2,ℝ)) : PSL2))
    (M : NNReal) (a E : ℝ≥0∞) :
    HasOriginalCuspCutoff lΓ.group γ M a E → HasOriginalCuspCutoff lΛ.group δ M a E := by
  intro hCut
  obtain ⟨φ,hφ,hRange,hPlateau,hArea,hEnergy⟩ := hCut
  let e := completeLiftedConjugacy Γ Λ lΓ lΛ C₀ hGroup
  obtain ⟨A₀,rfl⟩ := QuotientGroup.mk_surjective C₀
  have hProj (z : ℍ) : e (OrbitSurface.projection lΓ.group z) =
      OrbitSurface.projection lΛ.group (A₀ • z) :=
    completeLiftedConjugacy_projection Γ Λ lΓ lΛ _ hGroup z
  have hIso : Isometry e := completeLiftedConjugacy_isometry Γ Λ lΓ lΛ _ hGroup
  have hMP := completeLiftedConjugacy_measurePreserving Γ Λ lΓ lΛ _ hGroup
  have hMove (z : ℍ) : (δ : SL(2,ℝ)) • (A₀ • z) = A₀ • ((γ : SL(2,ℝ)) • z) := by
    change (QuotientGroup.mk (δ : SL(2,ℝ)) : PSL2) • ((QuotientGroup.mk A₀ : PSL2) • z) =
      (QuotientGroup.mk A₀ : PSL2) • ((QuotientGroup.mk (γ : SL(2,ℝ)) : PSL2) • z)
    rw [←hPeriod,←mul_smul,←mul_smul,mul_assoc,inv_mul_cancel,mul_one]
  have hDist (z : ℍ) : dist (A₀ • z) ((δ : SL(2,ℝ)) • (A₀ • z)) =
      dist z ((γ : SL(2,ℝ)) • z) := by
    rw [hMove,(isometry_smul ℍ A₀).dist_eq]
  have hCusp : e '' cuspRegion lΓ.group normInnerCut γ = cuspRegion lΛ.group normInnerCut δ := by
    ext q
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      refine ⟨A₀ • z,?_,(hProj z).symm⟩
      change dist (A₀ • z) ((δ : SL(2,ℝ)) • (A₀ • z)) < _
      rwa [hDist]
    · rintro ⟨z,hz,rfl⟩
      let w := A₀⁻¹ • z
      have hW : A₀ • w = z := smul_inv_smul A₀ z
      refine ⟨OrbitSurface.projection lΓ.group w,⟨w,?_,rfl⟩,?_⟩
      · change dist w ((γ : SL(2,ℝ)) • w) < _
        rwa [←hDist,hW]
      · rw [hProj,hW]
  let ψ := φ ∘ e.symm
  obtain ⟨hψ,hValues,hE,hA⟩ := conjugate_original_lipschitz_cutoff
    lΓ.group lΛ.group e A₀ hProj hIso hMP φ hφ
  refine ⟨ψ,hψ,fun q => hRange (e.symm q),?_,hA.trans_le hArea,hE.trans_le hEnergy⟩
  rw [←hCusp,←e.image_closure]
  rintro _ ⟨q,hq,rfl⟩
  change φ (e.symm (e q)) = 1
  rw [e.symm_apply_apply]
  exact hPlateau hq

/-- Exact agreement of the original old failure test whenever the old
complete group and the chosen physical cusp are conjugate by the same
PSL element. Coherent lift signs and local frame choices do not change it. -/
theorem original_cusp_cutoff_conjugate_lifts_iff
    (C₀ : PSL2) (hGroup : Γ.val.group.map (MulAut.conj C₀).toMonoidHom = Λ.val.group)
    (γ : lΓ.group) (δ : lΛ.group)
    (hPeriod : C₀ * (QuotientGroup.mk (γ : SL(2,ℝ)) : PSL2) * C₀⁻¹ =
      (QuotientGroup.mk (δ : SL(2,ℝ)) : PSL2))
    (M : NNReal) (a E : ℝ≥0∞) :
    HasOriginalCuspCutoff lΓ.group γ M a E ↔ HasOriginalCuspCutoff lΛ.group δ M a E := by
  refine ⟨original_cusp_cutoff_of_conjugate_lift Γ Λ lΓ lΛ C₀ hGroup γ δ hPeriod M a E,?_⟩
  have hPeriod' : C₀⁻¹ * (QuotientGroup.mk (δ : SL(2,ℝ)) : PSL2) * (C₀⁻¹)⁻¹ =
      (QuotientGroup.mk (γ : SL(2,ℝ)) : PSL2) := by
    rw [←hPeriod]
    group
  exact original_cusp_cutoff_of_conjugate_lift Λ Γ lΛ lΓ C₀⁻¹
    (conjugate_map_inverse Γ Λ C₀ hGroup) δ γ hPeriod' M a E

end IntrinsicOldCutoff

/-- All physical old WP labels use precisely the cutoff test of their own
decoded cusp. The developing dictionary records the deck translate at each
individual cusp, which is incorporated into the same exact PSL conjugacy. -/
theorem old_wp_original_cusp_cutoff_matches_tree_ae
    (D : ClassicalFiniteWPDictionary B N hs W F) :
    ∀ᵐ X ∂wpProbability G 0 (N+2),
      ∃ ht : Common.StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
      ∃ hN : (D.encode X).1.1.numLeaves = N,
      let R := F.realize ⟨(D.encode X).1,ht⟩
      let C := W.sourceCusps X
      letI := C.discrete
      letI := C.free
      letI := R.cusps.discrete
      letI := R.cusps.free
      ∀ (j : Fin (N+2)) (M : NNReal) (a E : ℝ≥0∞),
        let i := Fin.cast (congrArg (fun n => n+2) hN.symm) (labelMap N (D.encode X).2 j)
        HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M a E ↔
          HasOriginalCuspCutoff R.cusps.lift.group
            (R.cusps.atlas.generator (R.cusps.labels i)) M a E := by
  change ∀ᵐ X ∂((G.wpMeasure 0 (N+2) (fun _ => 0) univ)⁻¹ •
    G.wpMeasure 0 (N+2) (fun _ => 0)), _
  apply Measure.ae_smul_measure
  filter_upwards [D.geometry_ae] with X hX
  obtain ⟨ht,hN,A₀,hGroups,hLabels⟩ := hX
  refine ⟨ht,hN,?_⟩
  let R := F.realize ⟨(D.encode X).1,ht⟩
  let C := W.sourceCusps X
  let Γ := B.group 0 (N+2) hs X
  let Λ := actualGroup R.geometry.atlas R.geometry.holonomy
  let _ := C.discrete
  let _ := C.free
  let _ := R.cusps.discrete
  let _ := R.cusps.free
  have hGroup : Γ.val.group.map (MulAut.conj A₀).toMonoidHom = Λ.val.group := by
    ext g
    constructor
    · rintro ⟨h,hh,rfl⟩
      exact (hGroups h).mp hh
    · intro hg
      have hRewrite : A₀*(A₀⁻¹*g*A₀)*A₀⁻¹=g := by group
      refine ⟨A₀⁻¹*g*A₀,(hGroups _).mpr ?_,hRewrite⟩
      rwa [hRewrite]
  change ∀ (j : Fin (N+2)) (M : NNReal) (a E : ℝ≥0∞),
    let i := Fin.cast (congrArg (fun n => n+2) hN.symm) (labelMap N (D.encode X).2 j)
    HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M a E ↔
      HasOriginalCuspCutoff R.cusps.lift.group (R.cusps.atlas.generator (R.cusps.labels i)) M a E
  intro j M a E i
  obtain ⟨b,hb,hCompare⟩ := hLabels j
  let P₀ := b⁻¹*A₀
  have hb' : b⁻¹ ∈ Λ.val.group := Λ.val.group.inv_mem hb
  have hConj : Γ.val.group.map (MulAut.conj P₀).toMonoidHom = Λ.val.group := by
    rw [←WP.V5.IntrinsicLift.map_conj_comp, hGroup]
    exact Subgroup.mem_normalizer_iff_map_conj_eq.mp (Λ.val.group.le_normalizer hb')
  let γ := C.atlas.generator (C.labels j)
  let δ := R.cusps.atlas.generator (R.cusps.labels i)
  have hγ : (QuotientGroup.mk (γ : SL(2,ℝ)) : PSL2) = (C.peripheral.generator j : PSL2) :=
    (C.lift.projects γ).trans (C.generator_eq j).symm
  have hδ : (QuotientGroup.mk (δ : SL(2,ℝ)) : PSL2) = (R.cusps.peripheral.generator i : PSL2) :=
    (R.cusps.lift.projects δ).trans (R.cusps.generator_eq i).symm
  have hCusp : P₀ * (QuotientGroup.mk (γ : SL(2,ℝ)) : PSL2) * P₀⁻¹ =
      (QuotientGroup.mk (δ : SL(2,ℝ)) : PSL2) := by
    rw [hγ,hδ]
    calc
      _ = b⁻¹*(A₀*(C.peripheral.generator j : PSL2)*A₀⁻¹)*b := by dsimp [P₀]; group
      _ = _ := by rw [hCompare]; group; rfl
  exact original_cusp_cutoff_conjugate_lifts_iff Γ Λ C.lift R.cusps.lift P₀ hConj γ δ hCusp M a E

end WP.V5.CuspOpening
