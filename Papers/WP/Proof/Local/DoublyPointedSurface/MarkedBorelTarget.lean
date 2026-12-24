import Papers.WP.Proof.Local.DoublyPointedSurface.Normalization

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.DoubleSurface
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.Local.QuotientMassTransport

/-- TYPE-ONLY normal geometric Borel proposal. No proof/admission is supplied.
The codomain is the EXISTING full proper-GHP Borel sigma; the map adds exactly
one unit atom at the actual second point to the fixed physical quotient area.
No MTP, WP law, limit, statistical estimate or test-pullback field occurs. -/
def JointMarkedClassBorelTarget : Prop :=
  ∀ C : QuotientClassicalGeometry,
    @Measurable (SurfaceGroup × ℍ) ProperGHP inferInstance (borel ProperGHP)
      (fun p : SurfaceGroup × ℍ => markedClass C p.1 (root p.1) (projection p.1 p.2))

def classPairTest (C : QuotientClassicalGeometry) (F : DoublyHyperbolicClass C → ℝ≥0∞)
    (Γ : SurfaceGroup) (p q : OrbitSurface Γ) : ℝ≥0∞ := F (toDoublyClass C Γ p q)

/-- FULL all-test unimodularity target on the original unframed law. This is
a conclusion predicate, never a field of a source or a new external leaf.
All nonnegative Borel functions of the faithful ordered two-marked classes
are quantified, including coincident points and infinite-valued tests. -/
def IsUnimodularHyperbolicLaw (C : QuotientClassicalGeometry)
    (L : Measure (HyperbolicClass C)) : Prop :=
  IsProbabilityMeasure L ∧
    ∀ F : DoublyHyperbolicClass C → ℝ≥0∞, Measurable F →
      (∫⁻ x, classLeftIntegral C (classPairTest C F) x ∂L)=
        ∫⁻ x, classRightIntegral C (classPairTest C F) x ∂L

end WP.V5.Local.DoubleSurface
