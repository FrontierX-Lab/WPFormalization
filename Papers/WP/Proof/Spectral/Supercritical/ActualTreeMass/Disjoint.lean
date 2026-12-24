import Papers.WP.Proof.Spectral.Supercritical.ActualTreeMass.PrimitiveCollars

/-! All actual physical trimming collars are disjoint, from the genuine
simple/disjoint primitive catalogue and original standard collar geometry. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.ActualTreeMass
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.PrimitiveFermiPeriodic
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial Axial.Classification FreeLoops

variable (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

theorem actual_primitive_trimming_collars_disjoint
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀c∈F,InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (b : ℝ) (hb : ∀c∈F,Classes.length Gamma c<b) (hsmall : b≤(2*Real.exp 1)⁻¹) :
    Pairwise (fun c d : F=>Disjoint (actualPrimitiveTrimmingCollar Gamma c.val b)
      (actualPrimitiveTrimmingCollar Gamma d.val b)) := by
  let rep:=fun c : F=>Classes.representative Gamma c.val
  let gamma:=fun c : F=>primitiveFermiDeck Gamma c.val
  let hyp:=fun c : F=>primitiveFermiDeck_hyperbolic Gamma c.val
  let R:=fun c : F=>physicalTrimmingRadius (Classes.length Gamma c.val) b
  have hdeck (c : F) : (rep c).deck=deckEquiv Gamma (gamma c) :=
    ((deckEquiv Gamma).apply_symm_apply (rep c).deck).symm
  have hper (c : F) : Classes.length Gamma c.val=translationLength (gamma c:SL(2,ℝ)) :=
    representedAxis_period_eq Gamma (rep c) (gamma c) (hdeck c)
  have hw (c : F) : R c≤Real.arsinh (1/Real.sinh (translationLength (gamma c:SL(2,ℝ))/2)) := by
    rw [←hper c]
    have hh:=physical_trimming_outer_unit_lt_standard _ b (Classes.length_pos Gamma c.val) (hb _ c.property) hsmall
    dsimp only [R]
    linarith only [hh]
  intro c d hcd
  have haxes : Disjoint (OrbitSurface.projection Gamma '' range (hyperbolicAxis (gamma c) (hyp c)))
      (OrbitSurface.projection Gamma '' range (hyperbolicAxis (gamma d) (hyp d))) := by
    rw [←representedAxis_projected_trace_eq Gamma (rep c) (gamma c) (hyp c) (hdeck c),
      ←representedAxis_projected_trace_eq Gamma (rep d) (gamma d) (hyp d) (hdeck d)]
    exact hd c.val c.property d.val d.property (fun he=>hcd (Subtype.ext he))
  rw [actual_primitive_trimming_collar_eq_actualCollarImage,
    actual_primitive_trimming_collar_eq_actualCollarImage]
  change Disjoint (actualCollarImage Gamma (conjugator (gamma c) (hyp c)) (Classes.length Gamma c.val) (R c))
    (actualCollarImage Gamma (conjugator (gamma d) (hyp d)) (Classes.length Gamma d.val) (R d))
  rw [hper c,hper d]
  exact actual_simple_neck_images_disjoint Gamma (primitiveLoop Gamma (rep c)) (primitiveLoop Gamma (rep d))
    (primitiveLoop_simple_of_period_inj Gamma (rep c) (hs _ c.property))
    (primitiveLoop_simple_of_period_inj Gamma (rep d) (hs _ d.property))
    (primitiveLift Gamma (rep c)) (primitiveLift Gamma (rep d)) (fun _=>rfl) (fun _=>rfl)
    (gamma c) (gamma d) (primitiveLift_endpoints Gamma (rep c)) (primitiveLift_endpoints Gamma (rep d))
    (hyp c) (hyp d) haxes (R c) (R d) (hw c) (hw d)

end WP.V5.Stage1.ActualTreeMass
