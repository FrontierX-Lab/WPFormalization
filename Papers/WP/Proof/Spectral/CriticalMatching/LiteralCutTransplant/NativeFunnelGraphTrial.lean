import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.CompleteGraphMarking
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteCutPantsModel.CompleteCutModel
import Papers.WP.Proof.Spectral.Funnel.Energy.MovingGroundCutoff
import Papers.WP.Proof.Spectral.Funnel.Energy.NativeFunnelCut
import Papers.WP.Proof.Spectral.Funnel.Energy.RadialGraphTransplant
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.FiniteFamily

/-! The exact K.17 analytic trial on the literal finite-area target.
The only neighborhood input is the actual cut-cover injection at the
original good radius, the geometric event from K.11–K.12. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter Metric MeasureTheory Function WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Spectral.FunnelModes WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.MovingArea
open WP.V5.Spectral.NativeCorePI1Proof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral WP.V5.Spectral.NativeQuadraticWaistProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.External WP.External.HyperbolicPacking
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FiniteCutPantsModel WP.V5.Stage1.ReferenceCutModel
open WP.Geometry.HyperbolicModel.FiniteCut WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1.LocalTrialTransport WP.V5.Stage1.IsometricTransplant
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal

private theorem physical_buffer_in_intrinsic_neighborhood
    (Γ Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (C : Set ℍ) (hC : C.Nonempty) (hInv : Invariant Γ C)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ C)
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface (FiniteCut.pieceGroup Δ F z))
    (hIso : Isometry Φ) (hCore : Φ '' imageDomain Γ C = coreImage Δ F z)
    (b R' : ℝ) (hb : 0 ≤ b) (hBR : b < R') :
    imageDomain Γ C ∪ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) 1)) ⊆
      Φ ⁻¹' coreNeighborhood Δ F z R' := by
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  have hIntro (x : OrbitSurface Γ) (hx : infDist x (imageDomain Γ C) < R') :
      Φ x ∈ coreNeighborhood Δ F z R' := by
    obtain ⟨y,hy,hd⟩ := (infDist_lt_iff (hC.image (OrbitSurface.projection Γ))).mp hx
    have hFy : Φ y ∈ coreImage Δ F z := hCore ▸ mem_image_of_mem Φ hy
    change infDist (Φ x) (coreImage Δ F z) < R'
    exact (infDist_le_dist_of_mem hFy).trans_lt ((hIso.dist_eq x y).symm ▸ hd)
  intro q hq
  rcases hq with hq | hq
  · apply hIntro
    rw [infDist_zero_of_mem hq]
    exact hb.trans_lt hBR
  · obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hq
    apply hIntro
    change infDist (OrbitSurface.projection Γ (E.symm p)) (OrbitSurface.projection Γ '' C) < R'
    rw [OrbitSurface.infDist_projection_image_eq Γ C hC hInv]
    have hI : infDist (E.symm p) C ≤ infDist (E.symm p)
        (range (conjugateAxis (conjugator γ hγ))) :=
      infDist_le_infDist_of_subset hAxis (range_nonempty _)
    change infDist (E.symm p) C ≤ infDist (E.symm p) (range (hyperbolicAxis (γ : SL(2, ℝ)) hγ)) at hI
    rw [actual_upstairs_distance_Fermi] at hI
    change infDist (E.symm p) C ≤ |(E (E.symm p)).1| at hI
    rw [E.apply_symm_apply, abs_of_nonneg hp.1.1] at hI
    exact hI.trans_lt (hp.1.2.trans_lt hBR)

/-- The same closed physical buffer works for any prescribed good radius. -/
abbrev complete_cut_physical_buffer := @physical_buffer_in_intrinsic_neighborhood

/-- The original transported state is the radial cut of a positive unit
model ground state on its actual funnel, extended along the physical local
marking into the indicated target neighborhood. -/
def ActualTransplantedK17GroundState (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (V : Set (OrbitSurface Δ))
    (g : ℕ) (c β s : ℝ) (p : ActualOperator.H Δ) : Prop :=
  ∃ s₀ : Waist, s₀.val = s ∧
    let Γ := actualFunnelGroup s₀
    ∃ (hD : DiscreteTopology Γ) (hF : IsCancelSMul Γ ℍ),
      letI : DiscreteTopology Γ := hD
      letI : IsCancelSMul Γ ℍ := hF
      ∃ hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ),
        β = sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian Γ hG)) ∧
      ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
        (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (χ : ℝ → ℝ),
        ‖hu.1.2.toLp u‖ = 1 ∧ (∀ x, (u x).im = 0 ∧ 0 < (u x).re) ∧
        translationLength (γ : SL(2, ℝ)) = s ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧
        (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ≤ edgeRadius g c, χ r = 1) ∧
        (∀ r ≥ edgeRadius g c+edgeTransition c, χ r = 0) ∧
        ∃ (U : Set (ActualPDE.Surface Γ)) (e : U ≃ₜ V), IsOpen U ∧ IsOpen V ∧
          LocalMobiusInverse Γ Δ e ∧
          MeasurePreserving e ((OrbitSurface.area Γ).comap Subtype.val)
            ((OrbitSurface.area Δ).comap Subtype.val) ∧
          let f := transport e (fun x : U => actualFunnelRadialCutoff Γ γ hγ χ x.val • u x.val)
          ∃ hf : MemLp f 2 (OrbitSurface.area Δ), p = hf.toLp f

/-- The normalized version uses the original L² norm of the actual
transplanted cutoff. -/
def NormalizedTransplantedK17GroundState (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (V : Set (OrbitSurface Δ))
    (g : ℕ) (c β s : ℝ) (p : ActualOperator.H Δ) : Prop :=
  ∃ q : ActualOperator.H Δ, ActualTransplantedK17GroundState Δ V g c β s q ∧
    p = ((‖q‖⁻¹ : ℝ) : ℂ) • q

/-- The actual transported moving cutoff in the original WP area and
operator, with quantitative residual and physical measurable support. -/
def ActualNativeMovingFunnelTrial (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (V : Set (OrbitSurface Δ)) (g : ℕ) (c a β s : ℝ) : Prop :=
  let K := 4 * Real.sqrt 40 * uniformFunnelCutoffConstant
  let R := edgeRadius g c
  let l := edgeTransition c
  let k := Real.sqrt (1/4-β)
  ∃ (p q : ActualOperator.H Δ) (S : Set (OrbitSurface Δ)),
    (p,q) ∈ ActualOperator.closedDifferentialGraph Δ ∧
    MeasurableSet S ∧ S ⊆ V ∧ (∀ᵐ x ∂OrbitSurface.area Δ, x ∉ S → p x = 0) ∧
    (∀ᵐ x ∂OrbitSurface.area Δ, x ∉ V → q x = 0) ∧
    OrbitSurface.area Δ S ≤ ENNReal.ofReal (2*Real.pi) + ENNReal.ofReal (s * Real.sinh (R+l)) ∧
    1 - Real.exp (-2*k*R) ≤ ‖p‖^2 ∧ ‖p‖ ≤ 1 ∧
    ‖q - β • p‖ / c^2 ≤ K * Real.exp (-Real.sqrt a * (2 + Real.sqrt (c * Real.log g))) ∧
    OrbitSurface.area Δ V ≤ ENNReal.ofReal (2*Real.pi) +
      ENNReal.ofReal (s*Real.sinh (edgeGoodRadius g c)) ∧
    ActualTransplantedK17GroundState Δ V g c β s p

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- With the original complete native marking and actual injection at the
paper's good radius, the physical K.17 state is realized on the real
finite cut ambient quotient. No compact trial or transplanted graph
membership is an input. -/
theorem actual_native_K17_trial_of_complete_cut_marking
    (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist)
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (g : ℕ) (c a : ℝ) (hc' : 0 < c) (ha : 0 < a)
    (hDef : a*c^2 ≤ 1/4-actualFunnelEnergy FF s)
    (hinj : InjOn (FiniteCut.ambientMap Δ F z) (coreNeighborhood Δ F z (edgeGoodRadius g c))) :
    let Γ := actualFunnelGroup s
    let := FF.discrete s
    let := FF.free s
    let C := CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group
    ∀ (Φ : OrbitSurface Γ ≃ₜ OrbitSurface (FiniteCut.pieceGroup Δ F z)),
      Isometry Φ → MeasurePreserving Φ (OrbitSurface.area Γ) (OrbitSurface.area (FiniteCut.pieceGroup Δ F z)) →
      Φ '' imageDomain Γ C = coreImage Δ F z →
      ∀ A₀ : SL(2, ℝ), (∀ x : ℍ, Φ (OrbitSurface.projection Γ x) =
        OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) (A₀ • x)) →
        ActualNativeMovingFunnelTrial Δ (FiniteCut.ambientMap Δ F z '' coreNeighborhood Δ F z (edgeGoodRadius g c))
          g c a (actualFunnelEnergy FF s) s.val := by
  dsimp only
  let Γ := actualFunnelGroup s
  let := FF.discrete s
  let := FF.free s
  let Λ := sourceParabolicAtWaist s.val s.property
  let C := CoreCover.coreDomain Λ.val.group
  let β := actualFunnelEnergy FF s
  let k := Real.sqrt (1/4-β)
  let R := edgeRadius g c
  let l := edgeTransition c
  let R' := edgeGoodRadius g c
  let U := coreNeighborhood Δ F z R'
  intro Φ hIso hΦMP hCore A₀ hΦ
  obtain ⟨u,hu,_,γ,hγ,hnorm,hEig,hPositive,hLen,hProj,hTrace,hPeriod,hCover,o,ho,hSide⟩ :=
    actual_model_ground_funnel_geometry D M N FF hs s
  have hInv := lift_core_invariant Λ (literalWaistLift s)
  have hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C := by
    rw [← preimage_frontier Γ C hInv]
    intro x hx
    exact (hProj.trans hTrace) ▸ mem_image_of_mem _ hx
  have hL : 0 < l := inv_pos.mpr hc'
  have hR : l ≤ R := by
    rw [show l = 1/c by simp [l,edgeTransition,one_div]]
    exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (c*Real.log g)]) hc'.le
  have hNR : 0 < R := hL.trans_le hR
  have hk : 0 < k := Real.sqrt_pos.mpr (sub_pos.mpr (actual_funnel_energy_bounds FF s).2)
  have hkβ : 1/4-k^2 = β := by
    dsimp only [k]
    rw [Real.sq_sqrt (sub_nonneg.mpr (actual_funnel_energy_bounds FF s).2.le)]
    ring
  have hk' : Real.sqrt a * c ≤ k := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt ha.le] at hh
    have hK : k^2 = 1/4-β := by linarith only [hkβ]
    rw [hK] at hh
    exact (not_lt_of_ge hDef) hh
  have hCut := normalized_ground_funnel_cut_of_eigenspace Γ (FF.graph s) u β
    (actual_funnel_energy_bounds FF s).2 hu hEig hnorm γ hγ hPeriod
  obtain ⟨χ,hχ,hB,hNear,hFar,_,_,hw,d,hPair,_,hRes⟩ :=
    actual_normalized_ground_cut_at_K17 Γ u β k γ hγ hCut g c a hc' hk'
  let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
  let b := R+l+1/2
  have hab : R+l < b := by dsimp only [b]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hbR : b < R' := by dsimp only [b,R',edgeGoodRadius,R,l]; linarith
  have hU : IsOpen U := coreNeighborhood_open Δ F z R'
  have hClosed := CoreCover.coreDomain_closed Λ.val.group
  have hConv := CoreCover.coreDomain_convex Λ.val.group
  have hRegion : Φ ⁻¹' U = {x | Metric.infDist x (imageDomain Γ C) < R'} := by
    ext x
    change Metric.infDist (Φ x) (coreImage Δ F z) < R' ↔ Metric.infDist x (imageDomain Γ C) < R'
    rw [←hCore,Metric.infDist_image hIso]
  have hVArea : OrbitSurface.area Δ (FiniteCut.ambientMap Δ F z '' U) ≤
      ENNReal.ofReal (2*Real.pi) + ENNReal.ofReal (s.val*Real.sinh R') := by
    have hf := hΦMP.measure_preimage hU.measurableSet.nullMeasurableSet
    rw [cutCover_area_image Δ F z U hU.measurableSet hinj,←hf,hRegion]
    have hBound := actual_funnel_open_core_neighborhood_area_le Γ C hConv hInv o ho γ hγ hAxis
      hSide hCover hPeriod R' (hb.trans hbR.le)
    rwa [actual_native_model_core_area D M N FF hs s,hLen] at hBound
  have hBuffer := physical_buffer_in_intrinsic_neighborhood Γ Δ C ⟨o,interior_subset ho⟩ hInv
    γ hγ (hAxis.trans hClosed.frontier_subset) F z Φ hIso hCore b R' hb hbR
  let e := completeModelCutHomeomorph Γ Δ F z Φ U hU hinj
  obtain ⟨hf,hd,S,hS,hSV,hfZero,hArea,hGTarget,hMass,hDelta⟩ :=
    actual_funnel_radial_cutoff_graph_transplant Γ Δ (FF.graph s) C hClosed hConv hInv o ho
      γ hγ hAxis hSide hCover hPeriod (R+l) b (add_pos hNR hL) hab χ hFar
      (hU.preimage Φ.continuous) (cutCoverHomeomorph_target_open Δ F z U hU) e
      (completeModelCutHomeomorph_local_mobius Γ Δ F z Φ A₀ hΦ U hU hinj)
      (completeModelCutHomeomorph_measurePreserving Γ Δ F z Φ hΦMP U hU hinj)
      hBuffer u hw d hPair
  let p := hf.toLp _
  let q := hd.toLp _
  have hμ := actual_funnel_cutoff_support_area Γ C hClosed hInv γ hγ hAxis hCover hPeriod
    u (R+l) (add_nonneg hNR.le hL.le) χ hFar
  rw [actual_native_model_core_area D M N FF hs s,hLen] at hμ
  have hχB (r : ℝ) : |χ r| ≤ 1 := by rw [abs_of_nonneg (hB r).1]; exact (hB r).2
  have hu' : ActualPDE.IsEigenSection Γ (1/4-k^2) u := hkβ.symm ▸ hu
  have hMass1 : (∫ x, ‖u x‖^2 ∂OrbitSurface.area Γ) = 1 := by
    rw [← norm_toLp_sq_eq_integral (OrbitSurface.area Γ) u hu.1.2,hnorm,one_pow]
  have hMassLow := (actual_funnel_cutoff_square_mass Γ u k hk hu' γ hγ R hNR.le χ hχ.continuous
    hχB hNear hPeriod).2
  rw [hMass1,mul_one,← norm_toLp_sq_eq_integral (OrbitSurface.area Γ) w hw] at hMassLow
  have hMassHigh := (actual_funnel_radial_multiplier_L2 Γ γ hγ χ hχ.continuous.measurable
    hχB hPeriod u hu.1.2).choose_spec
  refine ⟨p,q,S,hGTarget,hS,hSV,?_,?_,?_,?_,?_,?_,hVArea,?_⟩
  · filter_upwards [hf.coeFn_toLp] with x hx hNot
    exact hx.trans (hfZero x hNot)
  · filter_upwards [hd.coeFn_toLp] with x hx hNot
    exact hx.trans (LocalTrialTransport.transport_off e _ hNot)
  · exact hArea.trans_le hμ
  · change _ ≤ ‖p‖^2
    rw [show ‖p‖ = ‖hw.toLp w‖ from hMass]
    exact hMassLow
  · change ‖p‖ ≤ 1
    rw [show ‖p‖ = ‖hw.toLp w‖ from hMass, ← hnorm]
    exact hMassHigh
  · change ‖q - β • p‖ / c^2 ≤ _
    rw [hDelta β]
    exact hRes
  · exact ⟨s,rfl,FF.discrete s,FF.free s,FF.graph s,rfl,u,hu,γ,hγ,χ,hnorm,hPositive,hLen,hχ,hB,hNear,hFar,
      _,e,hU.preimage Φ.continuous,cutCoverHomeomorph_target_open Δ F z U hU,
      completeModelCutHomeomorph_local_mobius Γ Δ F z Φ A₀ hΦ U hU hinj,
      completeModelCutHomeomorph_measurePreserving Γ Δ F z Φ hΦMP U hU hinj,hf,rfl⟩

/-- The exact K.17 model state on a genuine two-cusped pants cut of the
original surface. The full marking is constructed from the actual cut data;
the geometric hypothesis is the original good-radius injection. -/
theorem actual_native_K17_trial_of_original_pants_cut
    (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
    (hs : ∀ d ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ d).axis)
      (Ico 0 (Classes.length Δ d)))
    (hd : ∀ d ∈ F, ∀ e ∈ F, d ≠ e → Disjoint (Classes.trace Δ d) (Classes.trace Δ e))
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Δ F)
    (hgroup : FiniteCut.pieceGroup Δ F z = l.group)
    (hdomain : FiniteCut.pieceDomain Δ F z = CoreCover.coreDomain Γ.val.group)
    (Q : PeripheralSystem Γ 2) (bd : BoundarySystem Γ 1)
    (B : CofiniteSurfaceGroup) (P : PeripheralSystem B.val 3) (pants : ReferencePants B P 0)
    (hg : OriginalBD.geometricGenus Δ F z hz hf hs hd = 0)
    (g : ℕ) (c a : ℝ) (hc' : 0 < c) (ha : 0 < a)
    (hDef : a * c^2 ≤ 1/4 - actualFunnelEnergy FF ⟨bd.lengths 0, bd.lengths_pos 0⟩)
    (hinj : InjOn (FiniteCut.ambientMap Δ F z) (coreNeighborhood Δ F z (edgeGoodRadius g c))) :
    ActualNativeMovingFunnelTrial Δ
      (FiniteCut.ambientMap Δ F z '' coreNeighborhood Δ F z (edgeGoodRadius g c))
      g c a (actualFunnelEnergy FF ⟨bd.lengths 0, bd.lengths_pos 0⟩) (bd.lengths 0) := by
  let s : Waist := ⟨bd.lengths 0, bd.lengths_pos 0⟩
  obtain ⟨Φ,hIso,hMP,hCore,_,A₀,_,hΦ⟩ :=
    finite_cut_pants_complete_marking_for_lift Γ l Δ hf F hs hd z hz hgroup hdomain Q bd B P pants hg
      (literalWaistLift s)
  exact actual_native_K17_trial_of_complete_cut_marking D M N FF hs03 s Δ F z g c a hc' ha hDef hinj
    Φ hIso hMP hCore A₀ hΦ

end WP.V5.Stage1.LiteralCutTransplant
