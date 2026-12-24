import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedResidue

/-! Naturality of the residue under transport preserving the marked adjunction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open Scheme.IdealSheafData WP.Geometry.SectionConormal.Comparison Sections

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "I" => actualStableMarkingIdealModule
local notation "d" => Adjunction.marked
local notation "s₀" => Adjunction.scalarEnd

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt R) g (n + 1)) (k : Fin (n + 1))

local notation "σ" => sectionAt F k

variable {D : Type} [CommRing D] (G : StableMarkedCurveFamily (pt D) g (n + 1))

local notation "τ" => sectionAt G k

theorem section_commutes
    (v : G.prestable.curve ⟶ F.prestable.curve)
    (a : (Scheme.Modules.pullback v).obj (I F) ⟶ I G)
    (b : (Scheme.Modules.pullback v).obj (ideal σ) ⟶ ideal τ)
    (ha : a ≫ inclusion (Fresh.full G) =
      (Scheme.Modules.pullback v).map (inclusion (Fresh.full F)) ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso v).hom)
    (hb : b ≫ inclusion τ =
      (Scheme.Modules.pullback v).map (inclusion σ) ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso v).hom) :
    (Scheme.Modules.pullback v).map (sectionMap F k) ≫ b = a ≫ sectionMap G k := by
  apply (cancel_mono (inclusion τ)).mp
  rw [Category.assoc, Category.assoc, hb, ← Category.assoc, ← Functor.map_comp]
  have h₁ : sectionMap F k ≫ inclusion σ = inclusion (Fresh.full F) :=
    Divisor.mapIdeal_inclusion (section_le F k)
  have h₂ : sectionMap G k ≫ inclusion τ = inclusion (Fresh.full G) :=
    Divisor.mapIdeal_inclusion (section_le G k)
  rw [h₁,h₂,ha]


section
variable (f : G.prestable.curve ⟶ F.prestable.curve) (t : pt D ⟶ pt R)
    (e : sectionAt G k ≫ f = t ≫ sectionAt F k) (a : (Scheme.Modules.pullback f).obj (I F) ≅ I G)
    (ha : a.hom ≫ inclusion (Fresh.full G) =
      (Scheme.Modules.pullback f).map (inclusion (Fresh.full F)) ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso f).hom)

include ha in
theorem cotangent_transport :
    (Scheme.Modules.pullback t).map (cotangent F k).hom ≫
      conormalMap σ τ f t e =
    induced σ τ f t e a.hom ≫ (cotangent G k).hom :=
  induced_square σ τ f t e a.hom (beta σ τ f t e)
    (sectionMap F k) (sectionMap G k)
    (section_commutes F k G f a.hom _ ha (beta_inclusion σ τ f t e))

end

theorem residue_natural (f : G.prestable.curve ⟶ F.prestable.curve)
    (t : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R)) (e : τ ≫ f = t ≫ σ)
    (a : (Scheme.Modules.pullback f).obj (I F) ≅ I G)
    (b : (Scheme.Modules.pullback f).obj (K F) ≅ K G)
    (c : (Scheme.Modules.pullback f).obj (L F) ≅ L G)
    (ha : a.hom ≫ inclusion (Fresh.full G) =
      (Scheme.Modules.pullback f).map (inclusion (Fresh.full F)) ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso f).hom)
    (hb : conormalMap σ τ f t e ≫ (d G k).hom =
      (Scheme.Modules.pullback t).map (d F k).hom ≫ induced σ τ f t e b.hom)
    (hc : c.hom = transport f a b) :
    induced σ τ f t e c.hom ≫ (residueUnit G k).hom =
      (Scheme.Modules.pullback t).map (residueUnit F k).hom ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso t).hom := by
  rw [residue_presentation, residue_presentation, hc]
  exact residue_square σ τ f t e a b (cotangent F k) (cotangent G k)
    (d F k) (d G k) (conormalMap σ τ f t e)
    (cotangent_transport F k G f t e a ha) hb (s₀ F k) (s₀ G k) rfl rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
