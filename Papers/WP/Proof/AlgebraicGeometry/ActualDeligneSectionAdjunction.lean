import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSurjectiveFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneDerivativeSurjective

/-! Adjunction by the actual relative differential at every smooth Cartier section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
open TensorProduct KaehlerDifferential Opposite
open scoped TensorProduct

namespace Adjunction

variable {R : Type} [CommRing R] {X : Scheme.{0}} [X.IsSeparated]
    {p : X ⟶ Spec (CommRingCat.of R)}
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
    (σ : Spec (CommRingCat.of R) ⟶ X) [IsClosedImmersion σ]

local notation "M" => actualCanonicalModuleAtlasLine F
local notation "N" => Functor.obj (Scheme.Modules.pullback σ) (M)
local notation "η" => CategoryTheory.Adjunction.homEquiv
  (Scheme.Modules.pullbackPushforwardAdjunction σ) (M) (N) (𝟙 _)

variable [(ideal σ).IsQuasicoherent]

def Along (a : conormal σ ⟶ N) : Prop :=
  ∀ {x : X} {U : X.Opens} (hU : IsAffineOpen U)
    (hx : U ≤ (F x).originalOpen) (s : Γ(ideal σ, U)),
      ((Scheme.Modules.pullbackPushforwardAdjunction σ).homEquiv _ _ a).app U s =
        onIdeal F σ hU hx s

omit [(ideal σ).IsQuasicoherent] in
private theorem surjective (hσ : σ ≫ p = 𝟙 _) {x : X} {U : X.Opens} (hU : IsAffineOpen U)
    (hx : U ≤ (F x).originalOpen) (hs : Smooth (hU.fromSpec ≫ p))
    (a : conormal σ ⟶ N) (ha : Along F σ a) : Function.Surjective (a.app (σ ⁻¹ᵁ U)) := by
  let _ : (M).IsLocallyFree := actualCanonicalModuleAtlasLine_locallyFree F
  intro z
  obtain ⟨s, he⟩ := onIdeal_surjective F σ hσ hU hx hs z
  rw [← ha hU hx s, CategoryTheory.Adjunction.homEquiv_unit,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at he
  exact ⟨((Scheme.Modules.pullbackPushforwardAdjunction σ).unit.app (ideal σ)).app U s, he⟩

set_option maxHeartbeats 1000000 in
-- Both the original Cartier frame and canonical frame must be restricted to the same open.
theorem exists_iso (hσ : σ ≫ p = 𝟙 _)
    (hI : ∀ x : X, ∃ W : X.affineOpens, x ∈ W.val ∧
      Nonempty ((ideal σ).restrict W.val.ι ≅ unit W.val.toScheme))
    {Z : Scheme.{0}} (j : Z ⟶ X) [IsOpenImmersion j] [Smooth (j ≫ p)]
    (hj : Set.range σ ⊆ Set.range j) :
    ∃ e : conormal σ ≅ N, Along F σ e.hom := by
  obtain ⟨a, ha⟩ := exists_section_map F σ
  let Y := Spec (CommRingCat.of R)
  have ht (y : Y) : ∃ V : Y.Opens, y ∈ V ∧ IsIso ((Scheme.Modules.restrictFunctor V.ι).map a) := by
    let x := σ y
    obtain ⟨W, hxW, ⟨e⟩⟩ := hI x
    let T := (F x).originalOpen ⊓ W.val ⊓ j.opensRange
    have hT : x ∈ T := ⟨⟨(F x).originalOpen_mem, hxW⟩, hj ⟨y, rfl⟩⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, hUT⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      hT T.isOpen
    have h : U ≤ T := hUT
    have hK := h.trans (inf_le_left.trans inf_le_left)
    have hW := h.trans (inf_le_left.trans inf_le_right)
    have hs : Smooth (hU.fromSpec ≫ p) := by
      have hr : Set.range hU.fromSpec ⊆ Set.range j := by
        rw [hU.range_fromSpec]
        exact h.trans inf_le_right
      let v := IsOpenImmersion.lift j hU.fromSpec hr
      have hv : v ≫ j = hU.fromSpec := IsOpenImmersion.lift_fac _ _ _
      let _ : IsOpenImmersion (v ≫ j) := by rw [hv]; infer_instance
      let _ : IsOpenImmersion v := IsOpenImmersion.of_comp v j
      rw [← hv, Category.assoc]
      infer_instance
    let V := σ ⁻¹ᵁ U
    exact ⟨V, hx, over_iso a V (frame σ e V (σ.preimage_mono hW))
      (frame σ (actualCanonicalModuleAtlasLine_frame F x) V (σ.preimage_mono hK))
      (surjective F σ hσ hU hK hs a ha)⟩
  choose V hV h using ht
  have hc : iSup V = ⊤ :=
    top_unique (fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hV y⟩)
  let _ := BaseChange.isIso_of_scheme_restrictions a V hc h
  exact ⟨asIso a, ha⟩

end Adjunction

end WP.AlgebraicGeometry.MarkedCurves.Deligne
