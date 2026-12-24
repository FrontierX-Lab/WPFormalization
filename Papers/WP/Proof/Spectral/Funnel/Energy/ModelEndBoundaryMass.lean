import Papers.WP.Proof.Spectral.Funnel.Energy.NativeFunnelTail
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelBoundaryMass
import Papers.WP.Proof.Spectral.Funnel.Energy.CuspBoundaryMass
import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming

/-! Equation (K.21) on every end of the same original model ground state. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

universe u v w
namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.External WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates WP.Geometry.HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups

variable {Pψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Pψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- The two cusp classes and the exterior funnel use a single normalized
actual model ground state. The physical perimeter factors are the cusp
circumference 1/4 and the actual waist length. -/
theorem actual_model_ground_end_boundary_mass_K21
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    let k := Real.sqrt (1/4-β)
    ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|),
      ‖hu.1.2.toLp u‖=1 ∧
      hu.1.2.toLp u ∈ PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
      (∀ p, (u p).im=0 ∧ 0<(u p).re) ∧
      translationLength (γ:SL(2,ℝ))=s.val ∧
      (let e := (axialFermiChart (γ:SL(2,ℝ)) hγ).symm
       let f := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s.val
       (∫ p in OrbitSurface.projection Γ '' (e '' (Ioi (0:ℝ) ×ˢ Ico (0:ℝ) 1)),
         ‖u p‖^2 ∂OrbitSurface.area Γ) ≤
         (s.val*∫ t in Ico (0:ℝ) 1, ‖f (0,t)‖^2)/(2*k)) ∧
      ∀ c : ParabolicCuspClass Γ, ∃ g : primitiveParabolics Γ, ∃ P : SL(2,ℝ),
        Quotient.mk (parabolicCuspSetoid Γ) g = c ∧
        (inFrame P g.val = unipotent 1 ∨ inFrame P g.val = -unipotent 1) ∧
        (∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 4),
          ‖u p‖^2 ∂OrbitSurface.area Γ) ≤
          ((1/4)*∫ t in Ico (0:ℝ) 1, ‖actualLogCuspPullback Γ u P 4 (by norm_num) (0,t)‖^2)/(2*k) := by
  dsimp only
  let Γ := actualFunnelGroup s
  let := F.discrete s
  let := F.free s
  let β := actualFunnelEnergy F s
  let k := Real.sqrt (1/4-β)
  have hPos : 0<1/4-β := sub_pos.mpr (actual_funnel_energy_bounds F s).2
  have hk : 0<k := Real.sqrt_pos.mpr hPos
  have he : 1/4-k^2=β := by
    dsimp only [k]
    rw [Real.sq_sqrt hPos.le]
    ring
  obtain ⟨u,hu,c,γ,hγ,hN,hEig,hU,hLen,_,_,hInj,_,_⟩ :=
    actual_model_ground_funnel_geometry D M N F hs s
  have hu' : ActualPDE.IsEigenSection Γ (1/4-k^2) u := he.symm ▸ hu
  refine ⟨u,hu,γ,hγ,hN,hEig,hU,hLen,?_,?_⟩
  · simpa only [hLen,Real.cosh_zero,mul_one] using
      actual_funnel_end_mass_le_boundary_of_injective_cell Γ u k hk hu' γ hγ 0 hInj
  intro cP
  obtain ⟨g,P,hcP,hForm⟩ := exists_unit_cusp_class_frame Γ cP
  have hSub : ((fun z : ℍ => P • z) '' horoballStrip 1 4) ⊆
      ((fun z : ℍ => P • z) '' horoballStrip 1 1) :=
    image_mono (fun z hz => ⟨hz.1,(by norm_num : (1:ℝ)≤4).trans_lt hz.2⟩)
  have hI := (actual_unit_cusp_period_injective Γ P g.val g.property hForm).mono hSub
  exact ⟨g,P,hcP,hForm,actual_cusp_end_mass_le_boundary Γ u P 4 (by norm_num) g.val hForm k hk hu' hI⟩

end WP.V5.Spectral.FunnelModes
