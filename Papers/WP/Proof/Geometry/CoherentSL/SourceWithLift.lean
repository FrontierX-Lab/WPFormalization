import Papers.WP.Proof.Geometry.CoherentSL.Chosen
import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource
import Math.Geometry.PoincareAreaBasic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift

open Set MeasureTheory
open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource

/-- A coherent lift supplies the exact projected homomorphism existence
proposition used by the classical choice. -/
theorem exists_real_lifting_hom_of_lift {Γ : Subgroup PSL2} (l : SL2Lift Γ) :
    ∃ σ : Γ →* SL(2, ℝ), ∀ a : Γ,
      (QuotientGroup.mk (σ a) : PSL2) = (a : PSL2) := by
  refine ⟨l.group.subtype.comp l.equivalence.symm.toMonoidHom, ?_⟩
  intro a
  change (QuotientGroup.mk ((l.equivalence.symm a : l.group) : SL(2, ℝ)) : PSL2) =
    (a : PSL2)
  exact (l.projects (l.equivalence.symm a)).trans
    (congrArg Subtype.val (l.equivalence.apply_symm_apply a))

/-- The same choice constructor, applied to a proof of the exact original
existence proposition. -/
def liftFromExistence (Γ : Subgroup PSL2)
    (h : ∃ σ : Γ →* SL(2, ℝ), ∀ a : Γ,
      (QuotientGroup.mk (σ a) : PSL2) = (a : PSL2)) : SL2Lift Γ :=
  liftFromHom Γ h.choose h.choose_spec

/-- The stable WP source already provides a coherent lift of its actual deck. -/
def chosenWPLift
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {S : SourceBundle A hc} (W₀ : ClassicalWPSource S)
    (g n : ℕ) (hg : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :
    SL2Lift (sourceDeck (A.model g n X).surface) :=
  liftFromExistence _ (exists_real_lifting_hom_of_lift
    (show SL2Lift (sourceDeck (A.model g n X).surface) from
      ((W₀.typeData g n hg).sourceCusps X).lift))

/-- Any point of the original complete cusped source has stable signature.
A positive-area coordinate disk gives the strict Gauss--Bonnet inequality. -/
theorem ambientModelStable
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
    (hc : CompleteAmbient A) {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : WP.Stable g n := by
  let S := A.model g n X
  have hInterior : UpperHalfPlane.I ∈ interior S.surface.domain := by
    change UpperHalfPlane.I ∈ interior (A.model g n X).surface.domain
    rw [hc g n X, interior_univ]
    exact mem_univ _
  obtain ⟨r, hr, _, _, hArea⟩ := S.surface.local_area UpperHalfPlane.I hInterior
  have hVolume : 0 < (volume : Measure UpperHalfPlane) (Metric.ball UpperHalfPlane.I r) :=
    Metric.isOpen_ball.measure_pos volume ⟨UpperHalfPlane.I, Metric.mem_ball_self hr⟩
  have hPos : 0 < S.surface.area univ := by
    rw [← hArea _ Subset.rfl Metric.isOpen_ball.measurableSet] at hVolume
    exact hVolume.trans_le (measure_mono (subset_univ _))
  rw [S.gauss_bonnet] at hPos
  have hEuler : 0 < S.negativeEuler := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hPos
  have h := S.euler_eq
  rw [(A.topology g n X).1, (A.topology g n X).2, A.cusped g n X, add_zero] at h
  unfold WP.Stable
  omega

/-- The same coherent choice at each original model point, with no stability
parameter needed for the cusp label family. -/
def chosenAmbientWPLift
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {S : SourceBundle A hc} (W₀ : ClassicalWPSource S)
    (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) :
    SL2Lift (sourceDeck (A.model g n X).surface) :=
  chosenWPLift W₀ g n (ambientModelStable A hc X) X

/-- Proof irrelevance gives literally the same choice even when the provided
lift has different signs. -/
theorem liftFromExistence_eq_chosenSourceLift
    (S : QuotientSurface.{u})
    (h : ∃ σ : sourceDeck S →* SL(2, ℝ), ∀ a : sourceDeck S,
      (QuotientGroup.mk (σ a) : PSL2) = (a : PSL2)) :
    liftFromExistence (sourceDeck S) h = chosenSourceLift S := rfl

end WP.V5.Stage1.CoherentLift
