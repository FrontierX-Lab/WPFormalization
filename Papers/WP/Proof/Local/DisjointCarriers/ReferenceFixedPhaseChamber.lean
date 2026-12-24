import Papers.WP.Proof.Local.DisjointCarriers.ReferenceFixedPhasePhysicalReadout
import Papers.WP.Proof.Local.DisjointCarriers.ActualReferenceMovingChamber

/-! A fixed-length physical graph phase preserves the original marked
admissible slice on its literal retained chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel.Axial GraphSeam

variable {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths x.val c)}
  {τ : Fin r → ℝ} (F : ReferencePantsGraphFrames D x Pᵥ ρ τ)
  (hPrim : ∀ e j, prescribedReferenceCuffDeck D x Pᵥ ρ e j ^ F.sign e j =
    physicalAxisTranslation (F.frame e j) (x.val e))

variable (q : Fin D.components → C((Fin r → ℝ), PSL2)) (root : Fin D.components)

variable (hPaths : ∀ a b, ∃ w : Word (referenceFixedPhaseContinuousAlgebra F hPrim q) a b,
  w.eval = 1)

local notation "Btw" => (referenceFixedPhaseGraphBetween F hPrim q root hPaths)

set_option maxHeartbeats 1400000 in
-- The selected original chamber is transported through dependent deck equivalences.
/-- The actual original marked retained chamber stays admissible for every
real phase, with its original signed cusp labels and physical external lengths. -/
theorem actual_reference_fixed_phase_retains_mixed_chamber
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c)) (hRoot : q root = 1)
    (s : (Fin r → ℝ)) (Γ₀ : CofiniteSurfaceGroup) (cut₀ : Fin r → PSLAxis Γ₀.val)
    (P₀ : PeripheralSystem Γ₀.val n)
    (hDeck₀ : Deck Γ₀.val =
      generated ((F.withPhysicalPhase hPrim s).nativeAlgebra (fun c => q c s)))
    (hSimple₀ : IsSimpleCut Γ₀.val cut₀)
    (hAxis₀ : ∀ i, range (cut₀ i).axis =
      (F.withPhysicalPhase hPrim s).placedAxis (fun c => q c s) (i, 1))
    (hP₀ : ∀ j, (P₀.generator j : PSL2) = placedCuspDeck (ρ := ρ) (fun c => q c s) j)
    {k n₀ : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n₀} {L : Fin n₀ → ℝ}
    (ι : Fin k → Fin r) (hι : Injective ι) (c : Vertex Γ₀.val (cut₀ ∘ ι))
    (rho : BorderedWP.MarkedRepresentation P L)
    (hGroup : rho.val.hom.range = Deck (componentSurface Γ₀.val (cut₀ ∘ ι) c))
    (f : Deck R.val →* Deck Γ₀.val) (hBase : ∀ d, (f d : PSL2) = rho.val.hom d) :
    ReferenceFixedPhaseAdmissible (P := P) (L := L) F hPrim q root hPaths s Γ₀.val hDeck₀ f := by
  intro t
  have hPt := continuous_reference_length_identity_paths (fun s => (F.withPhysicalPhase hPrim s))
    (fun _ _ => continuous_const) (F.continuous_withPhysicalPhase_motion hPrim)
    (fun e : Fin r × Fin 2 => F.sign e.1 e.2) (fun _ _ => rfl) q hPaths t
  have hQt : q root t = 1 := congrArg (fun a : C((Fin r → ℝ), PSL2) => a t) hRoot
  obtain ⟨Γ,cut,hDeck,_,_,hSimple,hCut,_,Q,_,hQ⟩ :=
    (F.withPhysicalPhase hPrim t).actual_cofinite_parent_marked_geometry
      (fun c => q c t) (actual_childCuffAtlas (ρ := ρ)) root hQt hPt
  let e := (MulEquiv.subgroupCongr hDeck₀).trans
    ((Btw s t).trans (MulEquiv.subgroupCongr hDeck.symm))
  obtain ⟨H,K,hH,hAct,_,hDist,hC,hStab⟩ := actual_reference_moving_chamber_subfamily
    (F.withPhysicalPhase hPrim) (fun _ _ => continuous_const)
    (F.continuous_withPhysicalPhase_motion hPrim) (fun e : Fin r × Fin 2 => F.sign e.1 e.2)
    (fun _ _ => rfl) q root hPaths stock hRoot (fun _ => hPrim) s t Γ₀.val Γ.val
    cut₀ cut hDeck₀ hDeck hAxis₀ (fun j => (hCut j).2.1) ι (fun _ => rfl)
  obtain ⟨_,hCusp⟩ := actual_prescribed_moving_length_parabolics
    (F.withPhysicalPhase hPrim)
    (fun _ _ => continuous_const) (F.continuous_withPhysicalPhase_motion hPrim)
    (fun e : Fin r × Fin 2 => F.sign e.1 e.2) (fun _ _ => rfl) q root hPaths s t Γ₀.val Γ.val
    P₀ Q hDeck₀ hDeck hP₀ hQ
  have hRestrict {Γ : SurfaceGroup} (A : Fin r → PSLAxis Γ) (h : IsSimpleCut Γ A) :
      IsSimpleCut Γ (A ∘ ι) :=
    ⟨fun i => h.1 (ι i),fun i j hij => h.2 (ι i) (ι j) (hι.ne hij)⟩
  have hAdm := original_mixed_cofinite_chamber_retains_admissibility (cut₀ ∘ ι) (cut ∘ ι) c (K c)
    rho hGroup e (hRestrict cut₀ hSimple₀) (hRestrict cut hSimple) (hStab c) H hH hAct (hC c)
    hCusp hDist
  have hf : actualCoarseChamberDeckEmbedding (cut₀ ∘ ι) c rho hGroup = f := by
    apply MonoidHom.ext
    intro d
    apply Subtype.ext
    exact (hBase d).symm
  change BorderedWP.MixedAdmissible P L
    ⟨(Deck Γ.val).subtype.comp
      (e.toMonoidHom.comp (actualCoarseChamberDeckEmbedding (cut₀ ∘ ι) c rho hGroup))⟩ at hAdm
  rw [hf] at hAdm
  exact ⟨Γ.val,hDeck,hAdm⟩

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
