import Papers.WP.Proof.Local.DisjointCarriers.ActualReferenceMovingChamberScaled
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMovingCofiniteChamberPeriodicEnds

/-! Actual mixed markings vary continuously when external physical cusp
and geodesic labels stay on the same original zero-pattern face. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.BoundaryRelabelProposal GraphSeam
open WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial

variable {n r : ℕ} {D : MulticurveCutData n r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths (x t).val c)}
  {τ : X → Fin r → ℝ} (F : ∀ t, ReferencePantsGraphFrames D (x t) Pᵥ (ρ t) (τ t))
  (hρ : ∀ c (a : Deck (Rᵥ c).val), Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)
  (q : Fin D.components → C(X, PSL2)) (root : Fin D.components)
  (hPaths : ∀ a b, ∃ w : Word (continuousReferenceLengthAlgebra F hρ hF σ hσ q) a b, w.eval = 1)

local notation "Q[" t "]" => (fun c => q c t)
local notation "J[" t "]" => (F t).nativeAlgebra Q[t]
local notation "E[" s ";" t "]" => referenceLengthGraphBetween F hρ hF σ hσ q root hPaths s t

include hPaths in
/-- The actual original marked mixed representation varies continuously
with every named external length on its own fixed zero-pattern face. -/
theorem exists_actual_continuous_reference_mixed_chamber_varying_ends
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hRoot : q root = 1)
    (hFrame : ∀ t i j, prescribedReferenceCuffDeck D (x t) Pᵥ (ρ t) i j ^ (F t).sign i j =
      physicalAxisTranslation ((F t).frame i j) ((x t).val i))
    (s : X) (Γ₀ : CofiniteSurfaceGroup) (cut₀ : Fin r → PSLAxis Γ₀.val)
    (P₀ : PeripheralSystem Γ₀.val n)
    (hDeck₀ : Deck Γ₀.val = generated J[s]) (hSimple₀ : IsSimpleCut Γ₀.val cut₀)
    (hAxis₀ : ∀ i, range (cut₀ i).axis = (F s).placedAxis Q[s] (i, 1))
    (hP₀ : ∀ j, (P₀.generator j : PSL2) = placedCuspDeck (ρ := ρ s) Q[s] j)
    {k n₀ : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n₀}
    (L : X → Fin n₀ → ℝ) (hNonnegative : ∀ t i, 0 ≤ L t i)
    (hZero : ∀ t i, L t i = 0 ↔ L s i = 0)
    (ι : Fin k → Fin r) (hι : Injective ι)
    (c : Vertex Γ₀.val (cut₀ ∘ ι)) (ρ₀ : BorderedWP.MarkedRepresentation P (L s))
    (hGroup : ρ₀.val.hom.range = Deck (componentSurface Γ₀.val (cut₀ ∘ ι) c))
    (hLabels : ∀ t i, 0 < L s i → ∃ (j : Fin k) (d : Deck Γ₀.val),
      axisSet (ρ₀.val.hom (P.generator i)) ⊆
        (fun z : ℍ => (d : PSL2) • z) '' range (cut₀ (ι j)).axis ∧
      L t i = ((x t).val (ι j) / (x s).val (ι j)) * L s i) :
    ∃ f : ∀ t : X, BorderedWP.MarkedRepresentation P (L t),
      Continuous (fun t => (f t).val) ∧ (f s).val = ρ₀.val ∧
      (∀ t (d : Deck R.val), (f t).val.hom d =
        (E[s;t] ((MulEquiv.subgroupCongr hDeck₀)
          (actualCoarseChamberDeckEmbedding (cut₀ ∘ ι) c ρ₀ hGroup d))).val) ∧
      ∀ t, ∃ (Γ : CofiniteSurfaceGroup) (cut : Fin r → PSLAxis Γ.val)
        (C : Vertex Γ.val (cut ∘ ι)),
          (f t).val.hom.range = Deck (componentSurface Γ.val (cut ∘ ι) C) ∧
          IsSimpleCut Γ.val cut ∧ ∀ j, (cut j).period = (x t).val j := by
  let emb := actualCoarseChamberDeckEmbedding (cut₀ ∘ ι) c ρ₀ hGroup
  have hEmb : emb.range = componentStabilizer Γ₀.val (cut₀ ∘ ι) c := by
    ext d
    constructor
    · rintro ⟨a,rfl⟩
      have h : (emb a : PSL2) ∈ Deck (componentSurface Γ₀.val (cut₀ ∘ ι) c) :=
        hGroup ▸ ⟨a,rfl⟩
      obtain ⟨b,hb,heb⟩ := Subgroup.mem_map.mp h
      exact (Subtype.ext heb : b = emb a) ▸ hb
    · intro hd
      have h : (d : PSL2) ∈ ρ₀.val.hom.range := hGroup.symm ▸
        Subgroup.mem_map.mpr ⟨d,hd,rfl⟩
      obtain ⟨a,ha⟩ := h
      exact ⟨a,Subtype.ext ha⟩
  let e₀ := MulEquiv.subgroupCongr hDeck₀
  let u := continuousReferenceLengthRepresentation F hρ hF σ hσ q Γ₀ root hPaths s e₀
  let f (t : X) : Representation R := ⟨(u t).hom.comp emb⟩
  have hf : Continuous f := continuous_induced_rng.mpr (continuous_pi fun d =>
    continuous_reference_length_representation_word F hρ hF σ hσ q Γ₀ root hPaths s e₀ (emb d))
  have hData (t : X) : BorderedWP.MixedAdmissible P (L t) (f t) ∧
      ∃ (Γ : CofiniteSurfaceGroup) (cut : Fin r → PSLAxis Γ.val)
        (C : Vertex Γ.val (cut ∘ ι)), (f t).hom.range = Deck (componentSurface Γ.val (cut ∘ ι) C) ∧
          IsSimpleCut Γ.val cut ∧ ∀ j, (cut j).period = (x t).val j := by
    have hPt := continuous_reference_length_identity_paths F hρ hF σ hσ q hPaths t
    have hQt : q root t = 1 := congrArg (fun a : C(X, PSL2) => a t) hRoot
    obtain ⟨Γ,cut,hDeck,_,_,hSimple,hCut,_,Q,_,hQ⟩ :=
      (F t).actual_cofinite_parent_marked_geometry Q[t] (actual_childCuffAtlas (ρ := ρ t))
        root hQt hPt
    let e := (MulEquiv.subgroupCongr hDeck₀).trans
      (E[s;t].trans (MulEquiv.subgroupCongr hDeck.symm))
    obtain ⟨H,K,hH,hAct,_,hDist,hC,hStab⟩ := actual_reference_moving_chamber_subfamily_scaled
      F hρ hF σ hσ q root hPaths stock hRoot hFrame s t Γ₀.val Γ.val cut₀ cut hDeck₀ hDeck
      hAxis₀ (fun j => (hCut j).2.1) ι
    obtain ⟨_,hCusp⟩ := actual_prescribed_moving_length_parabolics F hρ hF σ hσ q root hPaths
      s t Γ₀.val Γ.val P₀ Q hDeck₀ hDeck hP₀ hQ
    have hRestrict {Γ : SurfaceGroup} (cut : Fin r → PSLAxis Γ) (h : IsSimpleCut Γ cut) :
        IsSimpleCut Γ (cut ∘ ι) :=
      ⟨fun i => h.1 (ι i),fun i j hij => h.2 (ι i) (ι j) (hι.ne hij)⟩
    have hAdm := original_moving_mixed_cofinite_chamber_retains_admissibility
      (cut₀ ∘ ι) (cut ∘ ι) c (K c) ρ₀ hGroup e (L t) (hNonnegative t) (hZero t)
      (hRestrict cut₀ hSimple₀) (hRestrict cut hSimple) (hStab c) H hH hAct (hC c) hCusp
      (fun j => (x t).val (ι j) / (x s).val (ι j))
      (fun j => div_pos ((x t).property (ι j)) ((x s).property (ι j))) hDist (hLabels t)
    refine ⟨hAdm,Γ,cut,K c,?_,hSimple,fun j => (hCut j).1⟩
    have hRange := congrArg (fun G : Subgroup (Deck Γ.val) => G.map (Deck Γ.val).subtype) (hStab c)
    change (f t).hom.range = (componentStabilizer Γ.val (cut ∘ ι) (K c)).map (Deck Γ.val).subtype
    rw [← hRange,Subgroup.map_map,← hEmb]
    rw [MonoidHom.map_range]
    rfl
  refine ⟨fun t => ⟨f t,(hData t).1⟩,hf,?_,fun _ _ => rfl,fun t => (hData t).2⟩
  refine congrArg (fun g => (⟨g⟩ : Representation R)) ?_
  apply MonoidHom.ext
  intro d
  let m := continuousReferenceLengthEquiv F hρ hF σ hσ q root hPaths s
  change (m (m.symm (e₀ (emb d)))).val = ρ₀.val.hom d
  rw [MulEquiv.apply_symm_apply]
  rfl

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
