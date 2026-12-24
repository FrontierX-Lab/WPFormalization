import Papers.WP.Proof.Local.WeilPetersson.ActualFrickeCoreHomeomorphArea
import Papers.WP.Proof.Local.WeilPetersson.ActualFrickeCoherentQuotientMarking
import Papers.WP.Proof.Local.WeilPetersson.ReferenceActualTopology
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Actual

/-! The literal original Fricke core for every coherent lift has the
physical source area, independently of the remaining boundary labels. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift

universe u v w

namespace WP.V5.Local.WeilPetersson

local instance (Γ : SurfaceGroup) : IsCancelSMul Γ.val.group ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Γ.val.group Γ.property.2

variable {Ppsi : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {g n : ℕ} {hs : Stable g n} (S : ClassicalWPTypeSource B g n hs)

/-- Exact native original convex-core area of the mixed Fricke input. -/
theorem actual_labelled_fricke_core_area (L : Fin n → ℝ)
    (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral L)
    (hfg : (BorderedWP.markedImage ρ).val.group.FG)
    (hnc : ¬ IsCyclic (Deck (BorderedWP.markedImage ρ)))
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ))) :
    ((FGCore.coreSurface (Deck (BorderedWP.markedImage ρ)) l hfg hnc).area univ).toReal =
      2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2) := by
  let Γ := BorderedWP.markedImage ρ
  letI : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  letI : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let m := classicalLift (Deck S.reference.val) S.reference.val.property.2
  letI : DiscreteTopology m.group := classicalLift_discrete (Deck S.reference.val)
    S.reference.val.property.2
  letI : IsCancelSMul m.group ℍ := classicalLift_free (Deck S.reference.val)
    S.reference.val.property.2
  let C := CoreCover.coreDomain (Deck Γ)
  have hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hfg hnc
  obtain ⟨e⟩ := exists_coherent_quotient_homeomorph_from_mixed_marking ρ m l
  have hArea := actual_bordered_canonicalArea_eq_cofinite_of_homeomorph l.group m.group C
    (FGCore.core_invariant (Deck Γ) l) (CoreCover.coreDomain_closed (Deck Γ))
    (CoreCover.coreDomain_convex (Deck Γ)) hGeo.2.1 hGeo.1.choose hGeo.1.choose_spec
    (CompactCoreBoundary.core_boundary_compact (Deck Γ) l hfg hnc) hGeo.2.2.1
    (S.reference_lift_area_ne_top m) e
  change (Geometry.HyperbolicModel.ConvexDomain.canonicalArea l.group C univ).toReal = _
  refine hArea.trans ?_
  rw [S.reference_lift_area]
  have hg : (2 : ℝ) < 2 * (g : ℝ) + (n : ℝ) := by exact_mod_cast hs
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith))]
  ring

end WP.V5.Local.WeilPetersson
