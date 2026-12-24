import Papers.WP.Proof.External.Classical.ActualNegativeGridSequences
import Papers.WP.Proof.Geometry.LocallyFreeModuleHomPullbackIso
import Papers.WP.Proof.Geometry.ModuleHomSheafPullback

/-! Evaluation cancels opposite twists of arbitrary sheaves by a genuine line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts

variable {X : Scheme.{0}} (L : X.Modules)
local notation "𝒪" => SheafOfModules.unit X.ringCatSheaf

/-- The actual dual of a sheaf on X. -/
abbrev lineDual := homSheaf X L 𝒪

/-- Twisting by a line, written using the internal Hom of its dual. -/
abbrev lineTwist (N : X.Modules) := homSheaf X (lineDual L) N

private abbrev ev (U : X.Opens) :
    Γ(lineDual L, U) →ₗ[Γ(X, U)] Γ(L, U) →ₗ[Γ(X, U)] Γ(𝒪, U) :=
  evaluation X L 𝒪 U

private theorem evr {U V : X.Opens} (h : V ≤ U) (a : Γ(lineDual L, U)) (b : Γ(L, U)) :
    (show X.Modules from 𝒪).presheaf.map (homOfLE h).op (ev L U a b) =
      ev L V ((lineDual L).presheaf.map (homOfLE h).op a)
        (L.presheaf.map (homOfLE h).op b) :=
  (overMapValue_naturality X L 𝒪 U a le_rfl h b).symm

private theorem dual_generator {U : X.Opens} (e : L.over U ≅ (𝒪).over U) :
    (overHomFrameIso X L 𝒪 e).inv.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U)) =
      (show Γ(lineDual L, U) from e.hom) := by
  let R := frameCoefficientEquiv X L 𝒪 e (le_refl U)
  change R.symm (1 : Γ(X, U)) = e.hom
  apply R.injective
  rw [R.apply_symm_apply]
  change (1 : Γ(X, U)) = unitSectionEquiv X 𝒪 U (e.inv ≫ e.hom)
  rw [e.inv_hom_id]
  rfl

set_option maxRecDepth 2900 in
set_option maxHeartbeats 1900000 in
-- At the dual generator the evaluation arrow is the original frame itself.
/-- The actual evaluation pairing gives the inverse of a negative twist,
without local freeness of its coefficient module. -/
def lineTwist_cancel {ι : Type} (O : ι → X.Opens) (hO : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ (𝒪).over (O i)) (N : X.Modules) :
    lineTwist L (homSheaf X L N) ≅ N := by
  let I := {p : ι × X.Opens // p.2 ≤ O p.1}
  let U (k : I) := k.val.2
  have hBasis : Opens.IsBasis (Set.range U) := by
    rw [Opens.isBasis_iff_nbhd]
    intro W x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
    exact ⟨W ⊓ O i, ⟨⟨(i, W ⊓ O i), inf_le_right⟩, rfl⟩, ⟨hx, hi⟩, inf_le_left⟩
  let f (k : I) := restrictedFrame X L (F k.val.1) k.property
  let g (k : I) := overHomFrameIso X L 𝒪 (f k)
  let c := actualBilinearSectionCurry X (lineDual L) L 𝒪 N (ev L) (evr L)
  have hm (k : I) : IsIso (actualBilinearSectionLeft X (lineDual L) L 𝒪 (ev L) (evr L)
      (U k) ((g k).inv.val.app (op (Over.mk (𝟙 (U k)))) (1 : Γ(X, U k)))) := by
    dsimp only [g]
    rw [dual_generator]
    change IsIso (f k).hom
    infer_instance
  let : IsIso c := actualBilinearSectionCurry_isIso_of_basis X (lineDual L) L 𝒪 N
    (ev L) (evr L) U hBasis g hm
  exact (asIso c).symm ≪≫ homUnitIso X N

end WP.NefFoundations.NativeCuts
