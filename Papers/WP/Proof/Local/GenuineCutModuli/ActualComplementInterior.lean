import Papers.WP.Proof.Local.BorderedSource.FixedCapOrbitNative
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedReferenceTupleGeometry
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPhysicalComplementWordLaw

/-! Marked reference tuples miss every inherited geodesic cuff of the physical complement. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false


open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource (ClassicalWPTypeSource GeometricMarkingGroup)
open WP.V5.Local.FullWordCut (axisSet_conjugate)
open WP.V5.Spectral (carrierBoundaryLengths)

universe u v w
open WP.V5.Local.CoreCover WP.V5.GenuineChildCut
open WP.V5.Local.FullWordCut (axisSet_inv)
private theorem tuple_imageAxis_simple_avoids {Γ Δ : SurfaceGroup} (h : Γ = Δ) (p : Deck Γ)
    (a : PSLAxis Γ) (hSimple : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (hAvoid : axisSet (p : PSL2) ⊆ cutOpen Γ (fun _ : Fin 1 => a)) :
    InjOn (projection Δ ∘ (imageAxis h a).axis) (Ico 0 (imageAxis h a).period) ∧
    axisSet (imageDeckEquiv h p : PSL2) ⊆ cutOpen Δ (fun _ : Fin 1 => imageAxis h a) := by
  subst Δ
  exact ⟨hSimple,hAvoid⟩

theorem marked_axis_inside_core_of_all_cuffs {Γ : SurfaceGroup} {m : ℕ}
    (D : BoundarySystem Γ m) (a : PSLAxis Γ)
    (hWalls : ∀ i, ∃ p : Deck Γ, pslConjugateOrInverse p (D.axis i).deck ∧
      axisSet (p : PSL2) ⊆ cutOpen Γ (fun _ : Fin 1 => a)) :
    range a.axis ⊆ interior (coreDomain Γ.val.group) := by
  let K := coreDomain Γ.val.group
  have hAx : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hIn : range a.axis ⊆ K := by
    rw [←axisSet_eq_range _ _ a.isometry a.period a.period_pos a.translates]
    exact axisSet_subset_core Γ.val.group (a.deck : PSL2) a.deck.property hAx
  intro z hz
  by_contra hn
  have hzBd : z ∈ frontier K := by
    rw [frontier,(coreDomain_closed Γ.val.group).closure_eq]
    exact ⟨hIn hz,hn⟩
  let w : CoreBoundary Γ := ⟨projection Γ z,z,hzBd,rfl⟩
  obtain ⟨i,hi⟩ := D.trace_cover w
  obtain ⟨p,⟨g,hg⟩,hAvoid⟩ := hWalls i
  have hAxSet : axisSet ((D.axis i).deck : PSL2) =
      (fun z : ℍ => (g : PSL2) • z) '' axisSet (p : PSL2) := by
    rcases hg with he | he
    · rw [he,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,axisSet_conjugate]
    · rw [he,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv,
        axisSet_conjugate,axisSet_inv]
  change projection Γ z ∈ projection Γ '' range (D.axis i).axis at hi
  rw [←axisSet_eq_range _ _ (D.axis i).isometry _ (D.axis i).period_pos
    (D.axis i).translates,hAxSet,image_image] at hi
  obtain ⟨q,hq,hProj⟩ := hi
  have hProjEq : projection Γ q = projection Γ z :=
    (projection_smul Γ g q).symm.trans hProj
  have haCut : projection Γ z ∈ downstairsCut Γ (fun _ : Fin 1 => a) :=
    mem_iUnion.mpr ⟨0,z,hz,rfl⟩
  apply hAvoid hq
  change projection Γ q ∈ downstairsCut Γ (fun _ : Fin 1 => a)
  rwa [hProjEq]


private theorem tuple_imageAxis_simple {Γ Δ : SurfaceGroup} (h : Γ = Δ) {r : ℕ}
    (b : Fin r → PSLAxis Γ) (hs : IsSimpleCut Γ b) :
    IsSimpleCut Δ (imageAxis h ∘ b) := by
  subst Δ
  exact hs

set_option maxHeartbeats 4500000 in
-- Both deck transports and the Fricke core catalogue depend on the marking.
theorem actual_positive_complement_tuple_interior
    {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ppsi}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {Source : SourceBundle A hc}
    {g n r : ℕ} {hStable : WP.Stable g n}
    (S : ClassicalWPTypeSource Source g n hStable)
    (L : Fin n → ℝ) (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral L)
    (l₀ : SL2Lift (Deck S.reference.val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (M : GeometricMarkingGroup S.referencePeripheral)
    (Act : BorderedWP.InversePrecompositionAction S.referencePeripheral L M)
    (a : Fin r → PSLAxis S.reference.val) (ha : IsSimpleCut S.reference.val a)
    (d : M.geometricAut) :
    ∃ b : Fin r → PSLAxis (BorderedWP.markedImage ρ), IsSimpleCut (BorderedWP.markedImage ρ) b ∧
      (∀ i, (b i).deck = markedReferenceDeckEquiv ρ (d.val (a i).deck)) ∧
      ∀ i, range (b i).axis ⊆ interior (coreDomain (BorderedWP.markedImage ρ).val.group) := by
  let Γ := BorderedWP.markedImage ρ
  let P := S.referencePeripheral
  obtain ⟨_,_,h⟩ := WP.V5.Local.WeilPetersson.Classical.labelled_fricke_core_metric S L ρ
  obtain ⟨_,D,label,hLabel⟩ := h l
  let σ : BorderedWP.MarkedRepresentation P L :=
    ⟨BorderedWP.precompose P L d⁻¹ ρ,Act.admissible d⁻¹ ρ⟩
  have hσ (q : Deck S.reference.val) : σ.val.hom q = ρ.val.hom (d.val q) := rfl
  have hΓ : BorderedWP.markedImage σ = Γ := markedImage_eq_of_precomposition ρ σ d hσ
  let l' := sameImageLift hΓ.symm l
  let _ : DiscreteTopology l'.group := ‹DiscreteTopology l.group›
  let _ : IsCancelSMul l'.group ℍ := ‹IsCancelSMul l.group ℍ›
  obtain ⟨b,hbs,hb⟩ := actual_marked_simple_cut_of_original_reference σ l₀ l' a ha
  refine ⟨imageAxis hΓ ∘ b,tuple_imageAxis_simple hΓ b hbs,?_,?_⟩
  · intro i
    apply Subtype.ext
    simp only [Function.comp_apply,imageAxis_deck,imageDeckEquiv_read]
    have hf := congrArg (fun x : Deck (BorderedWP.markedImage σ) => (x : PSL2)) (hb i)
    change ((b i).deck : PSL2) = σ.val.hom (a i).deck at hf
    exact hf.trans (hσ (a i).deck)
  intro i
  apply marked_axis_inside_core_of_all_cuffs D
  intro t
  obtain ⟨j,rfl⟩ := label.surjective t
  let p := markedReferenceDeckEquiv ρ (P.generator j.val)
  have hRel : pslConjugateOrInverse p (D.axis (label j)).deck := by
    obtain ⟨_,d,hd | hd⟩ := hLabel j
    · exact ⟨d,Or.inl (Subtype.ext hd)⟩
    · exact ⟨d,Or.inr (Subtype.ext hd)⟩
  refine ⟨p,hRel,?_⟩
  let p' := markedReferenceDeckEquiv σ (P.generator j.val)
  have hBavoid := marked_reference_cut_avoids_positive_cuff σ (a i) (b i) (hb i) j.val j.property
  let g := imageAxis hΓ (b i)
  obtain ⟨_,hA⟩ := tuple_imageAxis_simple_avoids hΓ p' (b i) (hbs.1 i) hBavoid
  obtain ⟨q,hq⟩ := peripheral_conjugate_of_precomposition ρ σ d hσ
    (imageDeckEquiv hΓ) (imageDeckEquiv_read hΓ) j.val
  change axisSet ((imageDeckEquiv hΓ p' : Deck Γ) : PSL2) ⊆ cutOpen Γ (fun _ : Fin 1 => g) at hA
  change imageDeckEquiv hΓ p' = q * p * q⁻¹ at hq
  rw [hq,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,axisSet_conjugate] at hA
  intro z hz
  exact (cutOpen_deck Γ (fun _ : Fin 1 => g) q z).mp (hA ⟨z,hz,rfl⟩)

end WP.V5.Local.BorderedSource
