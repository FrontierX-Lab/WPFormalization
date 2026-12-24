import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneScalarTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshTransport

/-! Pulling the total marking ideal down to the final section commutes with transport. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open TopologicalSpace

namespace Sections

variable {X Y S T : Scheme.{0}} (σ : S ⟶ X) (τ : T ⟶ Y)
    (f : Y ⟶ X) (t : T ⟶ S) (e : τ ≫ f = t ≫ σ)
    {M : X.Modules} {N : Y.Modules} (a : (Scheme.Modules.pullback f).obj M ⟶ N)

open WP.Geometry.ModuleHomSheaf.Pullback

theorem path (M : X.Modules) {N : Y.Modules}
    (a : (Scheme.Modules.pullback f).obj M ⟶ N) :
    (inverseImagePathIso f τ σ t e.symm).hom.app M ≫
      (Scheme.Modules.pullback τ).map a = induced σ τ f t e a := by
  let c := (Scheme.Modules.pullbackComp t σ).app M
  let d := (Scheme.Modules.pullbackComp τ f).app M
  let r := (Scheme.Modules.pullbackCongr e.symm).app M
  let w := (Scheme.Modules.pullback τ).map a
  change (c.hom ≫ r.hom ≫ d.inv) ≫ w = c.hom ≫ r.hom ≫ d.inv ≫ w
  rw [Category.assoc, Category.assoc]

theorem induced_square {M' : X.Modules} {N' : Y.Modules}
    (b : (Scheme.Modules.pullback f).obj M' ⟶ N') (i : M ⟶ M') (j : N ⟶ N')
    (h : (Scheme.Modules.pullback f).map i ≫ b = a ≫ j) :
    (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback σ).map i) ≫ induced σ τ f t e b =
      induced σ τ f t e a ≫ (Scheme.Modules.pullback τ).map j := by
  rw [← path, ← path]
  let r := (inverseImagePathIso f τ σ t e.symm).hom
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← h, CategoryTheory.Functor.map_comp]
  exact (r.naturality_assoc i _)

end Sections

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

open WP.Geometry.SectionConormal.Comparison Sections

namespace Fresh

variable {S T : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (G : StableMarkedCurveFamily T g (n + 1))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))

local notation "I" => actualStableMarkingIdealModule
local notation "L" => actualStableMarkedLogarithmicTwist

theorem last_commutes
    (v : G.prestable.curve ⟶ F.prestable.curve)
    (a : (Scheme.Modules.pullback v).obj (I F) ⟶ I G)
    (b : (Scheme.Modules.pullback v).obj (ideal (last F)) ⟶ ideal (last G))
    (ha : a ≫ inclusion (full G) = (Scheme.Modules.pullback v).map (inclusion (full F)) ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso v).hom)
    (hb : b ≫ inclusion (last G) =
      (Scheme.Modules.pullback v).map (inclusion (last F)) ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso v).hom) :
    (Scheme.Modules.pullback v).map (lastMap F) ≫ b = a ≫ lastMap G := by
  apply (cancel_mono (inclusion (last G))).mp
  rw [Category.assoc, Category.assoc, hb, ← Category.assoc, ← Functor.map_comp]
  have h₁ : lastMap F ≫ inclusion (last F) = inclusion (full F) :=
    Divisor.mapIdeal_inclusion (last_le F)
  have h₂ : lastMap G ≫ inclusion (last G) = inclusion (full G) :=
    Divisor.mapIdeal_inclusion (last_le G)
  rw [h₁,h₂,ha]


variable (f : G.prestable.curve ⟶ F.prestable.curve) (t : T ⟶ S)
    (e : last G ≫ f = t ≫ last F) (a : (Scheme.Modules.pullback f).obj (I F) ≅ I G)
    (ha : a.hom ≫ inclusion (full G) = (Scheme.Modules.pullback f).map (inclusion (full F)) ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso f).hom)

include ha in
theorem cotangent_transport :
    (Scheme.Modules.pullback t).map (cotangent F h).hom ≫
      conormalMap (last F) (last G) f t e =
    induced (last F) (last G) f t e a.hom ≫ (cotangent G k).hom :=
  induced_square (last F) (last G) f t e a.hom (beta (last F) (last G) f t e)
    (lastMap F) (lastMap G)
    (last_commutes F G f a.hom _ ha (beta_inclusion (last F) (last G) f t e))

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
