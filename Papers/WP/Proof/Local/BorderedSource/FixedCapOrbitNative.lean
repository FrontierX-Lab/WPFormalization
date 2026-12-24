import Papers.WP.Proof.Local.BorderedSource.NativeSimpleAxis
import Papers.WP.Proof.Local.BorderedSource.ReferenceOrbitSelector
import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveStabilizer
import Papers.WP.Proof.Local.WeilPetersson.Classical.FrickeCoreCalibration

/-! Every word in the selected fixed reference orbit is realized by a
simple interior primitive on the very same original positive-cuff model. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource (ClassicalWPTypeSource GeometricMarkingGroup)
open WP.V5.Local.FullWordCut (axisSet_conjugate)
open WP.V5.Spectral (carrierBoundaryLengths)

universe u v w

private theorem imageAxis_simple_avoids {Γ Δ : SurfaceGroup} (h : Γ = Δ) (p : Deck Γ)
    (a : PSLAxis Γ) (hSimple : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (hAvoid : axisSet (p : PSL2) ⊆ cutOpen Γ (fun _ : Fin 1 => a)) :
    InjOn (projection Δ ∘ (imageAxis h a).axis) (Ico 0 (imageAxis h a).period) ∧
    axisSet (imageDeckEquiv h p : PSL2) ⊆ cutOpen Δ (fun _ : Fin 1 => imageAxis h a) := by
  subst Δ
  exact ⟨hSimple,hAvoid⟩

/-- The exact original labelled one-positive-end Fricke boundary system
exhausts every actual core boundary trace by this inherited cuff class. -/
theorem actual_single_cuff_boundary_catalogue
    {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {Source : SourceBundle A hc}
    {k : ℕ} {hStable : WP.Stable 0 (k+1)}
    (S : ClassicalWPTypeSource Source 0 (k+1) hStable)
    (L : Fin 1 → ℝ)
    (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral (carrierBoundaryLengths k L))
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ))) :
    let Γ := BorderedWP.markedImage ρ
    let p := markedReferenceDeckEquiv ρ (S.referencePeripheral.generator (Fin.last k))
    ∃ (m : ℕ) (D : BoundarySystem Γ m), ∀ i, pslConjugateOrInverse p (D.axis i).deck := by
  dsimp only
  obtain ⟨_,_,h⟩ := WP.V5.Local.WeilPetersson.Classical.labelled_fricke_core_metric
    S (carrierBoundaryLengths k L) ρ
  obtain ⟨_,D,label,hLabel⟩ := h l
  refine ⟨_,D,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := label.surjective i
  have hj : j.val = Fin.last k := by
    have hPos := j.property
    revert hPos
    refine Fin.addCases ?_ ?_ j.val
    · intro z hz
      simp [carrierBoundaryLengths] at hz
    · intro z _
      apply Fin.ext
      have hz : z = 0 := Subsingleton.elim _ _
      simp [hz]
  obtain ⟨_,d,hd | hd⟩ := hLabel j
  · exact ⟨d,Or.inl (Subtype.ext (by rwa [hj] at hd))⟩
  · refine ⟨d,Or.inr (Subtype.ext ?_)⟩
    rwa [hj] at hd

variable {R : CofiniteSurfaceGroup} {k : ℕ} {P : PeripheralSystem R.val (k+1)}
  {L : Fin 1 → ℝ} (hL : ∀ i, 0 < L i)
  (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L))

local notation "Γ" => BorderedWP.markedImage ρ
local notation "e" => markedReferenceDeckEquiv ρ
local notation "p" => e (P.generator (Fin.last k))

include hL in
/-- Realize every allowed re-marking of the fixed original reference cut in
the actual native primitive catalogue of the same surface. -/
theorem native_curve_of_fixed_cap_reference_orbit_word
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (M : GeometricMarkingGroup P) (Act : BorderedWP.InversePrecompositionAction P (carrierBoundaryLengths k L) M)
    {B : BorderedGeometry.{u,v}} (C : CoreCoordinateRealization B.surface Γ)
    {m : ℕ} (D : BoundarySystem Γ m) (hWalls : ∀ i, pslConjugateOrInverse p (D.axis i).deck)
    (a : PSLAxis R.val)
    (hFixed : ∀ (σ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L))
      (_l' : SL2Lift (Deck (BorderedWP.markedImage σ)))
      [DiscreteTopology _l'.group] [IsCancelSMul _l'.group ℍ],
      ∃ b : PSLAxis (BorderedWP.markedImage σ),
        b.deck = markedReferenceDeckEquiv σ a.deck ∧
        IsSimpleCut (BorderedWP.markedImage σ) (fun _ : Fin 1 => b))
    (d : M.geometricAut) :
    ∃ γ : B.curves.Primitive, SimpleTrace B γ ∧ B.curves.trace γ ⊆ intrinsicInterior B ∧
      pslConjugateOrInverse (d.val a.deck) (primitiveReferenceWord ρ C γ) := by
  let σ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L) :=
    ⟨BorderedWP.precompose P (carrierBoundaryLengths k L) d⁻¹ ρ,Act.admissible d⁻¹ ρ⟩
  have hσ (q : Deck R.val) : σ.val.hom q = ρ.val.hom (d.val q) := rfl
  have hΓ : BorderedWP.markedImage σ = Γ := markedImage_eq_of_precomposition ρ σ d hσ
  let l' := sameImageLift hΓ.symm l
  let _ : DiscreteTopology l'.group := ‹DiscreteTopology l.group›
  let _ : IsCancelSMul l'.group ℍ := ‹IsCancelSMul l.group ℍ›
  obtain ⟨b,hb,hbs⟩ := hFixed σ l'
  have hLen : 0 < carrierBoundaryLengths k L (Fin.last k) := by
    have he : (Fin.natAdd k (0 : Fin 1) : Fin (k+1)) = Fin.last k := by apply Fin.ext; simp
    rw [←he]
    simpa only [carrierBoundaryLengths,Fin.append_right] using hL 0
  let p' := markedReferenceDeckEquiv σ (P.generator (Fin.last k))
  have hBavoid : axisSet (p' : PSL2) ⊆ cutOpen (BorderedWP.markedImage σ) (fun _ : Fin 1 => b) :=
    marked_reference_cut_avoids_positive_cuff σ a b hb (Fin.last k) hLen
  let g := imageAxis hΓ b
  obtain ⟨hSimple,hA⟩ := imageAxis_simple_avoids hΓ p' b (hbs.1 0) hBavoid
  obtain ⟨q,hq⟩ := peripheral_conjugate_of_precomposition ρ σ d hσ
    (imageDeckEquiv hΓ) (imageDeckEquiv_read hΓ) (Fin.last k)
  change axisSet ((imageDeckEquiv hΓ p' : Deck Γ) : PSL2) ⊆ cutOpen Γ (fun _ : Fin 1 => g) at hA
  change imageDeckEquiv hΓ p' = q * p * q⁻¹ at hq
  rw [hq,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,axisSet_conjugate] at hA
  have hAvoid : axisSet (p : PSL2) ⊆ cutOpen Γ (fun _ : Fin 1 => g) := by
    intro z hz
    exact (cutOpen_deck Γ (fun _ : Fin 1 => g) q z).mp (hA ⟨z,hz,rfl⟩)
  have hG := marked_axis_inside_core_of_single_cuff D p g hWalls hAvoid
  let γ := B.curves.classOf (C.markedAxisEquiv g)
  have hNative := native_class_simple_interior_of_marked_axis C g hSimple hG
  let g' := C.markedAxisEquiv.symm (B.curves.representative γ)
  have hEq : B.curves.classOf (C.markedAxisEquiv g') = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hg : g.deck = e (d.val a.deck) := by
    apply Subtype.ext
    rw [imageAxis_deck,imageDeckEquiv_read]
    have hf := congrArg (fun x : Deck (BorderedWP.markedImage σ) => (x : PSL2)) hb
    change (b.deck : PSL2) = σ.val.hom a.deck at hf
    exact hf.trans (hσ a.deck)
  have hRel : pslConjugateOrInverse g.deck g'.deck :=
    (C.marked_axis_class_eq_iff B.curves g g').mp hEq.symm
  rw [hg] at hRel
  refine ⟨γ,hNative.1,hNative.2,?_⟩
  simpa only [MulEquiv.symm_apply_apply,primitiveReferenceWord] using
    pslConjugateOrInverse_map (e).symm hRel

end WP.V5.Local.BorderedSource
