import Papers.WP.Proof.Local.DoublyPointedSurface.Faithfulness

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.DoubleSurface
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Statements
open WP.V5.Local.QuotientMassTransport

/-- The marked encoding uses the SAME actual whole-group conjugator. -/
theorem markedClass_reframe (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) (h : PSL2)
    (p q : OrbitSurface Γ) :
    markedClass C (reframedSurface Γ h) (reframePointEquiv Γ h p) (reframePointEquiv Γ h q)=
      markedClass C Γ p q := by
  let _ := metricSpaceFromSpecification Γ (C.geometry Γ)
  let _ := metricSpaceFromSpecification (reframedSurface Γ h) (C.geometry _)
  let e : OrbitSurface Γ ≃ᵢ OrbitSurface (reframedSurface Γ h) :=
    { reframePointEquiv Γ h with isometry_toFun := reframePointEquiv_isometry C Γ h }
  exact markedClass_isometry C Γ (reframedSurface Γ h) e
    (reframePointEquiv_measurePreserving C Γ h) p q

def rootDoubleClass (C : QuotientClassicalGeometry) (p : SurfaceGroup × ℍ) :
    DoublyHyperbolicClass C := toDoublyClass C p.1 (root p.1) (projection p.1 p.2)

/-- ALL ordered point pairs occur in the root-normalized coordinates. No
first/second-point restriction, diagonal exclusion or Borel selector is used. -/
theorem rootDoubleClass_surjective (C : QuotientClassicalGeometry) :
    Function.Surjective (rootDoubleClass C) := by
  intro x
  obtain ⟨Γ,p,q,hx⟩ := x.property
  obtain ⟨z,rfl⟩ := projection_surjective Γ p
  obtain ⟨w,rfl⟩ := projection_surjective Γ q
  let h := FrameArea.uprightFrame z
  have hp : reframePointEquiv Γ h (projection Γ z)=root (reframedSurface Γ h) := by
    rw [reframePointEquiv_projection]
    change projection _ (h⁻¹ • z)=projection _ UpperHalfPlane.I
    apply congrArg (projection (reframedSurface Γ h))
    exact inv_smul_eq_iff.mpr (FrameArea.uprightFrame_smul_I z).symm
  have he := markedClass_reframe C Γ h (projection Γ z) (projection Γ w)
  rw [hp,reframePointEquiv_projection] at he
  refine ⟨(reframedSurface Γ h,h⁻¹ • w),Subtype.ext ?_⟩
  exact he.trans hx

theorem doublyHyperbolicClass_countablySeparated (C : QuotientClassicalGeometry) :
    MeasurableSpace.CountablySeparated (DoublyHyperbolicClass C) := by
  let _ : MetricSpace WP.V5.MeasuredGeometry.ProperGHP :=
    WP.V5.MeasuredGeometry.CompactGlobal.properClassMetric
  let _ := properGHP_secondCountable
  change MeasurableSpace.CountablySeparated {x : WP.V5.MeasuredGeometry.ProperGHP //
    ∃ (Γ : SurfaceGroup) (p q : OrbitSurface Γ), markedClass C Γ p q=x}
  infer_instance

end WP.V5.Local.DoubleSurface
