import Papers.WP.Proof.Spectral.Funnel.Energy.NativeFunnelTail
import Papers.WP.Proof.Spectral.Funnel.Energy.ClosedFunnelRayleigh
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelCutoffArea
import Papers.WP.Proof.Spectral.Funnel.CoreArea.ActualFunnelCoreArea
import Papers.WP.Proof.Spectral.Huang.NativeQuadraticWaist.NativePantsVolume

/-! The physical cutoff estimates (K.15) and (K.16) on the original native
two-cusp model, with the same normalized ground state as (K.13)–(K.14). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.External WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.NativeCoreFrontierProof
open WP.V5.Spectral.FunnelCoreAreaProof WP.V5.Spectral.NativeQuadraticWaistProof
open WP.V5.Spectral.NativeCorePI1Proof WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Axial.Classification ConvexDomain
open scoped UpperHalfPlane MatrixGroups InnerProductSpace ENNReal

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- The simultaneous cutoff conclusions on a normalized model ground state. -/
def NormalizedGroundFunnelCut (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (β k : ℝ)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) : Prop :=
  let C := 4 * Real.sqrt 40 * uniformFunnelCutoffConstant
  ∀ R l : ℝ, 0 < l → l ≤ R →
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ≤ R, χ r = 1) ∧ (∀ r ≥ R+l, χ r = 0) ∧
      (∀ r, |deriv χ r| ≤ C / l) ∧ (∀ r, |deriv (deriv χ) r| ≤ C / l ^ 2) ∧
      let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
      ∃ hw : MemLp w 2 (OrbitSurface.area Γ), ∃ d : ActualOperator.H Γ,
        let W := hw.toLp w
        (W,d) ∈ ActualOperator.closedDifferentialGraph Γ ∧
        ‖d - β • W‖ ≤ C * l⁻¹ ^ 2 * Real.exp (-k*R) ∧
        0 < ‖W‖ ^ 2 ∧
        (inner ℂ W d).re / ‖W‖ ^ 2 - β ≤
          C * l⁻¹ ^ 2 * Real.exp (-2*k*R) / (1 - Real.exp (-2*k*R))

theorem normalized_ground_funnel_cut_of_eigenspace
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (β : ℝ) (hGap : β < 1/4)
    (hu : ActualPDE.IsEigenSection Γ β u)
    (hEig : hu.1.2.toLp u ∈ eigenspace (ActualOperator.laplacian Γ hG) β)
    (hnorm : ‖hu.1.2.toLp u‖ = 1)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    NormalizedGroundFunnelCut Γ u β (Real.sqrt (1/4-β)) γ hγ := by
  let k := Real.sqrt (1/4-β)
  have hk : 0 < k := Real.sqrt_pos.2 (sub_pos.mpr (hGap))
  have hkβ : 1/4-k^2 = β := by
    dsimp only [k]
    rw [Real.sq_sqrt (sub_nonneg.mpr (hGap).le)]
    ring
  have hu' : ActualPDE.IsEigenSection Γ (1/4-k^2) u := hkβ.symm ▸ hu
  have hn : ‖hu'.1.2.toLp u‖ = 1 := hnorm
  have hU : 0 < ‖hu'.1.2.toLp u‖ := by rw [hn]; exact zero_lt_one
  have hUGraph : let U := hu'.1.2.toLp u
      (U, (1/4-k^2 : ℝ) • U) ∈ ActualOperator.closedDifferentialGraph Γ := by
    let U := hu.1.2.toLp u
    change (U, (1/4-k^2 : ℝ) • U) ∈ ActualOperator.closedDifferentialGraph Γ
    rw [hkβ]
    exact actual_laplacian_graph_of_eigenvector Γ hG β U hEig
  intro R l hl hR
  obtain ⟨χ,hSm,hB,hNear,hFar,hD₁,hD₂,hw,d,hGraph,hRes,hMass,hE⟩ :=
    actual_closed_funnel_cut_K16_of_eigenGraph Γ hG u k hk hu' hU hUGraph γ hγ hinj R l hl hR
  refine ⟨χ,hSm,hB,hNear,hFar,hD₁,hD₂,hw,d,hGraph,?_,hMass,?_⟩
  · simpa only [hkβ, hn, mul_one] using hRes
  · simpa only [hkβ] using hE

/-- The physical area of the support of any such cutoff on this exact
model, including the two complete cusps. -/
def GroundFunnelCutoffSupportBound (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (s : ℝ)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ χ : ℝ → ℝ, (∀ r ≥ T, χ r = 0) →
    let w (z : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ z • u z
    OrbitSurface.area Γ (tsupport w) ≤ ENNReal.ofReal (2*Real.pi) +
      ENNReal.ofReal (s * Real.sinh T)

/-- The exact original native core area, without any auxiliary choice of
a bordered moduli point as an input. -/
theorem actual_native_model_core_area (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let C := CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group
    OrbitSurface.area Γ (imageDomain Γ C) = ENNReal.ofReal (2*Real.pi) := by
  dsimp only
  let x : Fin 1 → ℝ := fun _ => s.val
  have hx (i : Fin 1) : 0 < x i := s.property
  have hMod : Nonempty (G.Moduli 0 3 (carrierBoundaryLengths 2 x)) := by
    by_contra hNo
    let : IsEmpty (G.Moduli 0 3 (carrierBoundaryLengths 2 x)) := not_nonempty_iff.mp hNo
    have hVol := actual_pants_volume G (carrierBoundaryLengths 2 x)
      (carrier_lengths_nonnegative 2 x hx)
    have he : (Set.univ : Set (G.Moduli 0 3 (carrierBoundaryLengths 2 x))) = ∅ := by
      ext p
      exact isEmptyElim p
    rw [wpVolume, he, measure_empty, ENNReal.toReal_zero] at hVol
    exact zero_ne_one hVol
  exact actual_SL_funnel_core_area D M N hs x hx (Classical.choice hMod)

/-- The normalized original native model ground state admits the physical
cutoff vectors of (K.15)–(K.16), on its own closed Laplacian and actual area.
The single numerical cutoff constant is shared by all original waist sizes. -/
theorem actual_model_ground_funnel_cut_K15_K16_with_area (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    let k := Real.sqrt (1 / 4 - β)
    ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
      ‖hu.1.2.toLp u‖ = 1 ∧ translationLength (γ : SL(2, ℝ)) = s.val ∧
      GroundFunnelCutoffSupportBound Γ u s.val γ hγ ∧
      NormalizedGroundFunnelCut Γ u β k γ hγ := by
  dsimp only
  let Γ := actualFunnelGroup s
  let := F.discrete s
  let := F.free s
  let β := actualFunnelEnergy F s
  let Λ := sourceParabolicAtWaist s.val s.property
  let C := CoreCover.coreDomain Λ.val.group
  obtain ⟨u,hu,_,γ,hγ,hnorm,hEig,_,hLen,hProj,hTrace,hInj,hCover,_⟩ :=
    actual_model_ground_funnel_geometry D M N F hs s
  have hArea : OrbitSurface.area Γ (imageDomain Γ C) = ENNReal.ofReal (2*Real.pi) :=
    actual_native_model_core_area D M N F hs s
  have hInv := lift_core_invariant Λ (literalWaistLift s)
  have hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C := by
    rw [← preimage_frontier Γ C hInv]
    intro z hz
    exact (hProj.trans hTrace) ▸ mem_image_of_mem _ hz
  have hSup : GroundFunnelCutoffSupportBound Γ u s.val γ hγ := by
    intro T hT χ hχ
    have ha := actual_funnel_cutoff_support_area Γ C (CoreCover.coreDomain_closed _) hInv
      γ hγ hAxis hCover hInj u T hT χ hχ
    simpa only [hArea,hLen] using ha
  exact ⟨u,hu,γ,hγ,hnorm,hLen,hSup,
    normalized_ground_funnel_cut_of_eigenspace Γ (F.graph s) u β (actual_funnel_energy_bounds F s).2
      hu hEig hnorm γ hγ hInj⟩

theorem actual_model_ground_funnel_cut_K15_K16 (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    let k := Real.sqrt (1 / 4 - β)
    ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
      ‖hu.1.2.toLp u‖ = 1 ∧ translationLength (γ : SL(2, ℝ)) = s.val ∧
      NormalizedGroundFunnelCut Γ u β k γ hγ := by
  dsimp only
  let Γ := actualFunnelGroup s
  let := F.discrete s
  let := F.free s
  let β := actualFunnelEnergy F s
  obtain ⟨u,hu,_,γ,hγ,hnorm,hEig,_,hLen,_,_,hInj,_,_,_⟩ :=
    actual_model_ground_funnel_tail_with_injective_cell D M N F hs s
  exact ⟨u,hu,γ,hγ,hnorm,hLen,
    normalized_ground_funnel_cut_of_eigenspace Γ (F.graph s) u β (actual_funnel_energy_bounds F s).2
      hu hEig hnorm γ hγ hInj⟩

end WP.V5.Spectral.FunnelModes
