import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneDerivativeOnIdeal

/-! Actual differential descent from affine charts to the section conormal. -/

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

variable {R : Type} [CommRing R] {X Y : Scheme.{0}} [X.IsSeparated]
    {p : X ⟶ Spec (CommRingCat.of R)}
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) (σ : Y ⟶ X)

local notation "M" => actualCanonicalModuleAtlasLine F
local notation "N" => Functor.obj (Scheme.Modules.pullback σ) (M)
local notation "P" => Functor.obj (Scheme.Modules.pushforward σ) (N)
local notation "η" => CategoryTheory.Adjunction.homEquiv
  (Scheme.Modules.pullbackPushforwardAdjunction σ) (M) (N) (𝟙 _)

theorem onIdeal_restrict {U V : X.Opens} {x y : X}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (hx : U ≤ (F x).originalOpen) (hy : V ≤ (F y).originalOpen)
    (s : Γ(ideal σ, U)) :
    onIdeal F σ hV hy (openModuleRestriction (ideal σ) h s) =
      openModuleRestriction (P) h (onIdeal F σ hU hx s) := by
  have he : (inclusion σ).app V (openModuleRestriction (ideal σ) h s) =
      X.presheaf.map (homOfLE h).op ((inclusion σ).app U s) :=
    PresheafOfModules.naturality_apply (inclusion σ).val (homOfLE h).op s
  rw [onIdeal_apply, onIdeal_apply, he, actualValuationAtlasDerivative_compare F hV hy
    (h.trans hx), ← actualValuationAtlasDerivative_restrict F hU hV h hx]
  exact PresheafOfModules.naturality_apply (η).val (homOfLE h).op _

variable [(ideal σ).IsQuasicoherent]

theorem exists_section_map :
    ∃ a : conormal σ ⟶ N, ∀ {x : X} {U : X.Opens} (hU : IsAffineOpen U)
      (hx : U ≤ (F x).originalOpen) (s : Γ(ideal σ, U)),
        ((Scheme.Modules.pullbackPushforwardAdjunction σ).homEquiv _ _ a).app U s =
          onIdeal F σ hU hx s := by
  let I := Σ x : X, {U : X.affineOpens // U.val ≤ (F x).originalOpen}
  let U (i : I) := i.2.val
  have hc : (⨆ i, (U i).val) = ⊤ := by
    apply top_unique
    intro x _
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨⟨x, ⟨⟨_, (F x).originalOpen_isAffine⟩, le_rfl⟩⟩, (F x).originalOpen_mem⟩
  let q (i : I) := onIdeal F σ (U i).property i.2.property
  obtain ⟨a, ha⟩ := exists_actualModuleHom_of_affineCoverSectionMaps
    (ideal σ) (P) U hc q (fun i j =>
      ⟨onIdeal F σ ((U i).property.inf (U j).property) (inf_le_left.trans i.2.property),
        onIdeal_restrict F σ _ _ inf_le_left _ _, onIdeal_restrict F σ _ _ inf_le_right _ _⟩)
  let e := (Scheme.Modules.pullbackPushforwardAdjunction σ).homEquiv (ideal σ) (N)
  refine ⟨e.symm a, ?_⟩
  intro x V hV hx s
  change (e (e.symm a)).app V s = _
  rw [Equiv.apply_symm_apply]
  exact DFunLike.congr_fun (ha ⟨x, ⟨⟨V, hV⟩, hx⟩⟩) s

end Adjunction

end WP.AlgebraicGeometry.MarkedCurves.Deligne
