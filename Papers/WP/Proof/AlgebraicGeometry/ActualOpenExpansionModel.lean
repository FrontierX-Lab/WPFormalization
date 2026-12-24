import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionModification
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealSeparatingReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedIrreducibleMarks

/-! Extend a stable subconfiguration by a single additional section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace OpenExpansion

variable {g n : ℕ}

variable {V L : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field L] [Algebra V L] [IsFractionRing V L]

local notation "A" => Spec (CommRingCat.of V)
local notation "k" => Spec (CommRingCat.of L)
local notation "η" => Spec.algebraMap V L
local notation "o" => IsLocalRing.closedPoint V

open StableMarkedFamilyOver StableReal SepTree.Attach

variable [Algebra ℂ V] [IsAlgClosed L]

theorem from_model (hr : 2 < 2 * g + n) (G : StableMarkedCurveFamily k g (n + 1))
    (hG : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (h : ModelExists V (actualStableSelectedMarks Fin.castSuccEmb G hG)) :
    ModelExists V G ∨ collision (V := V) G hG := by
  obtain ⟨B, ⟨z⟩⟩ := h
  obtain ⟨i, s, _, ⟨b⟩⟩ := AtlasAt.valuation_model L (covers hr (Spec.algebraMap ℂ V) B)
  let Y := families hr i
  let r := z ≫ (cartesianStableFamilyFunctor η).map b ≫
    ((cartesianStableFamilyComposition s η).app Y.family).hom
  rcases or_collision Y.family G hG s r Y.ground with H | ⟨a, i₀, ha, hu, hi⟩
  · exact Or.inl H
  exact Or.inr (collision_of_chart Y.family G hG s r a i₀ ha hu hi)

/-- For positive genus and an irreducible underlying curve, any nonempty
selection of the labels remains stable. -/
theorem nonempty_selection {m : ℕ} (i : Fin (m + 1) ↪ Fin n)
    (G : StableMarkedCurveFamily k g n) [IrreducibleSpace ↥G.prestable.curve] (hg : 0 < g)
    (ground : k ⟶ Spec (CommRingCat.of ℂ)) :
    HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks i G) := by
  let a : Fin 1 ↪ Fin (m + 1) := Fin.castLEEmb (by omega)
  have H := actualSelectedOneStable ground (a.trans i) G hg (geometrically_irreducible G)
  intro K _ _ t
  let F := actualPrestableSelectedMarks i G
  let q := pullback.snd F.projection t
  let s := fibreMarks F t
  let r := fibreMarks (actualPrestableSelectedMarks (a.trans i) G) t
  let _ : Finite (MarkedFamilyIso q q r r) := H K t
  let f : MarkedFamilyIso q q s s → MarkedFamilyIso q q r r :=
    fun e => ⟨e.iso, e.hom_over, fun j => e.marks (a j)⟩
  exact Finite.of_injective f fun _ _ he =>
    MarkedFamilyIso.ext_iso (congrArg (fun e : MarkedFamilyIso q q r r => e.iso) he)

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
