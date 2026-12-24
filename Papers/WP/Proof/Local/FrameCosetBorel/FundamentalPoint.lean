import Papers.WP.Proof.Local.FrameFundamental.Domain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane
namespace WP.V5.Local.FrameCoset
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Stage1

/-- Pointwise uniqueness in the literal Dirichlet frame set. The existence
step applies the already proved FOR-EVERY-MEASURE FD to dirac g; it does not
upgrade a volume-a.e. assertion. Actual freeness proves whole-frame uniqueness. -/
theorem existsUnique_frame_representative (Γ : SurfaceGroup) (g : PSL2) :
    ∃! r : PSL2, r∈frameFundamentalSet Γ ∧ r*g⁻¹∈Γ.val.group := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  have hf := FrameFundamental.frameFundamentalSet_isFundamentalDomain Γ (Measure.dirac g)
  have hex : ∃ a : Deck Γ, a • g∈frameFundamentalSet Γ := by
    simpa only [ae_dirac_eq,Filter.eventually_pure] using hf.ae_covers
  obtain ⟨a,ha⟩ := hex
  let r : PSL2 := (a : PSL2)*g
  have hr : r∈frameFundamentalSet Γ := ha
  refine ⟨r,⟨hr,?_⟩,?_⟩
  · dsimp [r]
    simpa only [mul_inv_cancel_right] using a.property
  · intro b hb
    rcases hb with ⟨hb,hbg⟩
    have hbr : b*r⁻¹∈Γ.val.group := by
      have he : b*r⁻¹=(b*g⁻¹)*(a : PSL2)⁻¹ := by dsimp [r];group
      rw [he]
      exact Γ.val.group.mul_mem hbg (Γ.val.group.inv_mem a.property)
    let d : Deck Γ := ⟨b*r⁻¹,hbr⟩
    have he : b=(d : PSL2)*r := by dsimp [d];group
    have hp : projection Γ (b • UpperHalfPlane.I)=projection Γ (r • UpperHalfPlane.I) := by
      rw [he,mul_smul]
      exact projection_smul Γ d (r • UpperHalfPlane.I)
    have hpoints : b • UpperHalfPlane.I=r • UpperHalfPlane.I :=
      NativeQuotient.dirichletDomain_injOn Γ hb hr hp
    have hd : d=1 := by
      apply IsCancelSMul.right_cancel d 1 (r • UpperHalfPlane.I)
      rw [one_smul]
      change (b*r⁻¹) • (r • UpperHalfPlane.I)=r • UpperHalfPlane.I
      simpa only [mul_smul,inv_smul_smul] using hpoints
    have hval : b*r⁻¹=1 := congrArg Subtype.val hd
    exact mul_inv_eq_one.mp hval

/-- A concrete chosen function; its measurability is separately proved from
its exact pointwise Borel graph, never assumed for choice. -/
def canonicalFrameRep (Γ : SurfaceGroup) (g : PSL2) : PSL2 :=
  (existsUnique_frame_representative Γ g).choose

theorem canonicalFrameRep_property (Γ : SurfaceGroup) (g : PSL2) :
    canonicalFrameRep Γ g∈frameFundamentalSet Γ ∧ (canonicalFrameRep Γ g)*g⁻¹∈Γ.val.group :=
  (existsUnique_frame_representative Γ g).choose_spec.1

theorem canonicalFrameRep_iff (Γ : SurfaceGroup) (g r : PSL2) :
    r=canonicalFrameRep Γ g ↔ r∈frameFundamentalSet Γ ∧ r*g⁻¹∈Γ.val.group := by
  constructor
  · rintro rfl
    exact canonicalFrameRep_property Γ g
  · intro hr
    exact (existsUnique_frame_representative Γ g).choose_spec.2 r hr

end WP.V5.Local.FrameCoset
