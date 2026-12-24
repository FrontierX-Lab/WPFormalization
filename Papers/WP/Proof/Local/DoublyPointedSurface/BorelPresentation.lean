import Papers.WP.Proof.Local.DoublyPointedSurface.MarkedBorelTarget
import Papers.WP.Proof.Local.FrameCosetBorel.States

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory Function
open scoped ENNReal
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.DoubleSurface
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.QuotientMassTransport WP.V5.Local.TupleIntegral

/-- A standard-Borel source and countably separated genuine quotient
presentations determine the SAME Borel test domain. This generic OWN
comparison does not assume a test-pullback result as a source field. -/
theorem measurableEquiv_of_same_presentation
    (hMarked : JointMarkedClassBorelTarget) (C : QuotientClassicalGeometry)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    (q : SurfaceGroup × ℍ → Z) (hq : Measurable q) (hqSurj : Surjective q)
    (hFibres : ∀ a b : SurfaceGroup × ℍ, rootDoubleClass C a=rootDoubleClass C b ↔ q a=q b) :
    ∃ e : DoublyHyperbolicClass C ≃ᵐ Z, ∀ a : SurfaceGroup × ℍ, e (rootDoubleClass C a)=q a := by
  let _ := FrameCoset.actual_surfaceGroup_standardBorel
  let _ := doublyHyperbolicClass_countablySeparated C
  let p := rootDoubleClass C
  have hp : Surjective p := rootDoubleClass_surjective C
  have hpMeas : Measurable p := (hMarked C).subtype_mk
  let f : DoublyHyperbolicClass C → Z := fun x => q (Classical.choose (hp x))
  let g : Z → DoublyHyperbolicClass C := fun z => p (Classical.choose (hqSurj z))
  have hfp (a : SurfaceGroup × ℍ) : f (p a)=q a :=
    (hFibres _ _).mp (Classical.choose_spec (hp (p a)))
  have hgq (a : SurfaceGroup × ℍ) : g (q a)=p a :=
    (hFibres _ _).mpr (Classical.choose_spec (hqSurj (q a)))
  have hfg (z : Z) : f (g z)=z := by
    obtain ⟨a,rfl⟩ := hqSurj z
    rw [hgq,hfp]
  have hgf (x : DoublyHyperbolicClass C) : g (f x)=x := by
    obtain ⟨a,rfl⟩ := hp x
    rw [hfp,hgq]
  have hf : Measurable f := by
    apply (Measurable.measurable_comp_iff_of_surjective hpMeas hp).mp
    convert hq using 1
    exact funext hfp
  have hg : Measurable g := by
    apply (Measurable.measurable_comp_iff_of_surjective hq hqSurj).mp
    convert hpMeas using 1
    exact funext hgq
  let e : DoublyHyperbolicClass C ≃ᵐ Z :=
    { toEquiv :=
        { toFun := f
          invFun := g
          left_inv := hgf
          right_inv := hfg }
      measurable_toFun := hf
      measurable_invFun := hg }
  exact ⟨e,hfp⟩


/-- Every Borel test on the faithful actual two-marked carrier is an original
represented isometry-invariant test. Only the explicit, UNINHABITED normal
marked-class Borel target is used; no test-pullback source field is added. -/
theorem classPairTest_invariant (C : QuotientClassicalGeometry)
    (F : DoublyHyperbolicClass C → ℝ≥0∞) : IsometryInvariantPairTest C (classPairTest C F) := by
  intro Γ Δ
  dsimp only
  intro e he p q
  apply congrArg F
  apply Subtype.ext
  exact markedClass_isometry C Γ Δ e he p q

theorem classPairTest_jointly_measurable (hMarked : JointMarkedClassBorelTarget)
    (C : QuotientClassicalGeometry) (F : DoublyHyperbolicClass C → ℝ≥0∞)
    (hF : Measurable F) :
    Measurable (fun a : SurfaceGroup × ℍ => classPairTest C F a.1 (root a.1) (projection a.1 a.2)) :=
  hF.comp ((hMarked C).subtype_mk)

/-- FULL all-Borel-test conclusion over the ORIGINAL unframed law. Its only
extra prerequisite beyond the already-proved represented MTP is the exact
normal JointMarkedClassBorelTarget; this packet supplies NO proof of it. -/
theorem original_unframed_law_unimodular_of_marked_borel
    (hMarked : JointMarkedClassBorelTarget) (C : QuotientClassicalGeometry)
    (η : Measure SurfaceGroup) (hη : IsProbabilityMeasure η)
    (hInv : ∀ h : PSL2, η.map (fun Γ => reframedSurface Γ h)=η) :
    IsUnimodularHyperbolicLaw C (unframedQuotientLaw C η) := by
  let _ := hη
  refine ⟨unframedQuotientLaw_isProbability C η,?_⟩
  intro F hF
  exact original_unframed_law_mass_transport C η hη hInv (classPairTest C F)
    (classPairTest_invariant C F) (classPairTest_jointly_measurable hMarked C F hF)

end WP.V5.Local.DoubleSurface
