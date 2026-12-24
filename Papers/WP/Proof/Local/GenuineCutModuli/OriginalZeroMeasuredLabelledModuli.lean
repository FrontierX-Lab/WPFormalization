import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRankZeroPlacedRelabel
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalZeroPeripheralRelabelMeasure

/-! The measured complete relabelling uses the original moduli source
and retains the given cusp order in that same actual ambient group. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W₀ : ClassicalWPSource SB) (J : ClassicalBorderedSlices W₀)
  {g n : ℕ} (hg : WP.Stable g n)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

local instance zeroMeasuredDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (chosenSourceLift (A.model g n X).surface).group :=
  source_lift_discrete (A.model g n X).surface _
local instance zeroMeasuredFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ :=
  source_lift_free (A.model g n X).surface _

/-- A true complete original child of the same type has the parent's WP
measure after the fixed actual cusp relabelling. A marked representative
of its image has the full ambient group and every prescribed cusp word. -/
theorem exists_original_zero_measured_labelled_moduli_equiv
    (hLabels : SourceLabelsAgree A hc β W₀ hg)
    {a b : ℕ} (ha : a = g) (hb : b = n) (st : WP.Stable a b)
    (L : Fin b → ℝ) (hZero : L = fun _ => 0) (σ : Fin b ≃ Fin n) :
    let P := (W₀.typeData a b st).referencePeripheral
    ∃ f : G.Moduli g n (fun _ => 0) ≃ᵐ G.Moduli a b L,
      MeasurePreserving f (G.wpMeasure g n (fun _ => 0)) (G.wpMeasure a b L) ∧
      ∀ X : G.Moduli g n (fun _ => 0),
        let Γ := SB.group g n hg X
        let l := chosenSourceLift (A.model g n X).surface
        ∃ (ρ : BorderedWP.MarkedRepresentation P L) (q : PSL2),
          (J.typeSource a b st).toOriginal L (by rw [hZero]; exact fun _ => le_rfl)
            (BorderedWP.toModuli ρ) = f X ∧
          (BorderedWP.markedImage ρ).val.group.map (MulAut.conj q).toMonoidHom = Deck Γ ∧
          ∀ j : Fin b, ∃ e : Deck Γ,
            (e : PSL2) = q * ρ.val.hom (P.generator j) * q⁻¹ ∧
            pslConjugateOrInverse e (l.equivalence (cuspClassPrimitive l.group (β X (σ j))).val) := by
  subst a
  subst b
  subst L
  dsimp only
  let P := (W₀.typeData g n hg).referencePeripheral
  let S := W₀.typeData g n hg
  let D := J.typeSource g n hg
  let hL : ∀ i : Fin n, 0 ≤ (0 : ℝ) := fun _ => le_rfl
  let Z := D.toOriginal (fun _ => 0) hL
  obtain ⟨r,hr⟩ := original_zero_peripheral_relabel_measure_preserving W₀ J hg σ
  let f := (Z.symm.trans (r.moduliHomeomorph P (fun _ => 0)).toMeasurableEquiv).trans Z
  have hF : MeasurePreserving f (G.wpMeasure g n (fun _ => 0)) (G.wpMeasure g n (fun _ => 0)) :=
    (D.measure_preserving (fun _ => 0) hL).comp
      ((moduli_measurePreserving_of_marked D.family r (fun _ => 0) hL hr).comp
        ((D.measure_preserving (fun _ => 0) hL).symm Z))
  refine ⟨f,hF,fun X => ?_⟩
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (S.moduli.symm X)
  have hX : S.moduli (FN.toUnmarkedClass ρ) = X := by
    change S.moduli (Quot.mk _ ρ) = X
    rw [hρ,S.moduli.apply_symm_apply]
  subst X
  let ρ₀ : BorderedWP.MarkedRepresentation P (fun _ => 0) :=
    ⟨ρ.val,(D.family.zero.admissible_iff ρ.val).mpr ρ.property⟩
  let τ := r.move P (fun _ => 0) ρ₀
  obtain ⟨q,e,hQ,hE,hCusp⟩ := exists_original_zero_relabelled_ambient_placement A hc W₀ J hg β hLabels ρ r
  refine ⟨τ,q,?_,hQ,fun j => ⟨e (P.generator j), hE _,hCusp j⟩⟩
  have hParent : Z (BorderedWP.toModuli ρ₀) = S.moduli (FN.toUnmarkedClass ρ) := by
    change D.toOriginal (fun _ => 0) hL (BorderedWP.toModuli ρ₀) = S.moduli (FN.toUnmarkedClass ρ)
    rw [D.zero_map,D.family.zero.moduli_rep]
  change Z (BorderedWP.toModuli τ) = Z ((r.moduliHomeomorph P (fun _ => 0))
    (Z.symm (S.moduli (FN.toUnmarkedClass ρ))))
  rw [←hParent,Z.symm_apply_apply,r.moduliHomeomorph_rep]

end WP.V5.GenuineChildCut
