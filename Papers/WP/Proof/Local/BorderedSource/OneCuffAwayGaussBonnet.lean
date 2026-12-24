import Papers.WP.Proof.Local.BorderedSource.OneCuffAwayModel
import Papers.WP.Proof.Local.BorderedSource.OneCuffCutCuspCount
import Papers.WP.Proof.Local.BorderedSource.SingletonCutBoundary

/-! The Gauss–Bonnet area of the actual away shore, with the original
cusp labels and a single genuine physical boundary circle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Local.FN WP.V5.Local.CuspLabels WP.V5.Stage1
open WP.V5.Spectral (carrierBoundaryLengths)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (waistOpenSide)
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut (separating_singleton_cut_boundary_card)

universe u v

/-- The physical area in the Q.7 selector is computed by the actual
geometric genus and original cusp label count of that very component. -/
theorem actual_one_cuff_positive_away_gauss_bonnet
    {Q : CofiniteSurfaceGroup} {k : ℕ} {P : PeripheralSystem Q.val (k+1)}
    {x : Fin 1 → ℝ} (hx : ∀ i, 0 < x i)
    (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k x))
    {B : BorderedGeometry.{u,v}}
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
    (R : BoundaryRealization B) (hb : B.boundaries = 1) (j : Fin B.boundaries)
    (γ : B.curves.Primitive) (hs : SimpleTrace B γ) (hInt : B.curves.trace γ ⊆ intrinsicInterior B) :
    let Γ := BorderedWP.markedImage ρ
    let root := curveParam B (R.curve j) 0
    let U := (B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ root
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let cut : Fin 1 → PSLAxis Γ := fun _ => a
    let P₀ := markedCuspPeripherals hx ρ
    0 < B.surface.area U →
    ∃ (y : ℍ) (hy : y ∈ CutTree.cutOpen Γ cut) (A : BorderedGeometry.{0,0}),
      A.surface.area univ = B.surface.area U ∧ A.boundaries = 1 ∧
      A.cusps = cuspCount Γ cut P₀ (ConnectedComponents.mk ⟨y,hy⟩) ∧
      (B.surface.area U).toReal =
        2 * Real.pi * (2 * (A.genus : ℝ) +
          (cuspCount Γ cut P₀ (ConnectedComponents.mk ⟨y,hy⟩) : ℝ) - 1) := by
  dsimp only
  intro hPos
  let Γ := BorderedWP.markedImage ρ
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let P₀ := markedCuspPeripherals hx ρ
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_free (Deck Γ) l
  obtain ⟨z,y,c,A,hy,hTrace,_,hArea,hCusps,hBound,_,hzS,hyS,hSep,_,hsS,_⟩ :=
    actual_one_cuff_positive_away_model_geometry l C R hb j γ hs hInt hPos
  have hy' : y ∈ CutTree.cutOpen Γ cut := by
    have hT : CutTree.downstairsCut Γ cut = projection Γ '' axisSet (a.deck : PSL2) := by
      rw [axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates]
      simp only [CutTree.downstairsCut,cut,pslAxisTrace,iUnion_const]
    change projection Γ y ∉ CutTree.downstairsCut Γ cut
    rw [hT]
    exact hy.1
  have hClass : B.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hLength := (C.marked_axis_class_length_trace B.curves a).1
  rw [hClass] at hLength
  have hNative : InjOn (markedAxisCorePoint a) (Ico 0 (B.curves.length γ)) :=
    (CoreCoordinateRealization.native_simple_iff_marked B C γ).mp hs
  rw [hLength] at hNative
  have hSimple : InjOn (fun t => projection Γ (a.axis t)) (Ico 0 a.period) :=
    fun _ hu _ hv he => hNative hu hv (Subtype.ext he)
  have hC : A.cusps = cuspCount Γ cut P₀ (ConnectedComponents.mk ⟨y,hy'⟩) :=
    hCusps.trans (matched_singleton_cusp_count Γ l a c hTrace hSimple P₀ y hy')
  have hB : A.boundaries = 1 :=
    hBound.trans (separating_singleton_cut_boundary_card l.group c hsS z y hzS hyS hSep)
  refine ⟨y,hy',A,hArea,hB,hC,?_⟩
  rw [←hArea,A.gauss_bonnet,ENNReal.toReal_ofReal (by positivity),←hC]
  have hEuler : (A.negativeEuler : ℝ) + 2 = 2*(A.genus : ℝ) + (A.cusps : ℝ) + (A.boundaries : ℝ) := by
    exact_mod_cast A.euler_eq
  rw [hB] at hEuler
  apply congrArg (fun t : ℝ => 2 * Real.pi * t)
  norm_num at hEuler
  linarith only [hEuler]

end WP.V5.Local.BorderedSource
