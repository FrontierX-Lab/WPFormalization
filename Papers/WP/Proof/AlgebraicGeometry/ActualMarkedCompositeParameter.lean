import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedFrameOnComposite

/-! Compare the base change via a marked chart with a specified common parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {B C S T : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily B g n)
    (f : C ⟶ B) (p : T ⟶ C) (k : Fin n)

local notation "F₁" => cartesianStableFamily F f
local notation "F₂" => cartesianStableFamily F (p ≫ f)
local notation "P" => Scheme.Modules.pullback
local notation "J" => Scheme.Modules.pullbackComp

def directMap {t : T ⟶ B} (h : p ≫ f = t) :
    cartesianStableFamily (F₁) p ⟶ cartesianStableFamily F t :=
  ((cartesianStableFamilyComposition f p).app F).hom ≫
    eqToHom (congrArg (cartesianStableFamily F) h)

def chartSection (r : unit C ≅ (P f).obj (markedCotangent F k)) :
    unit T ≅ markedCotangent (cartesianStableFamily (F₁) p) k :=
  inducedFrame (F₁) p k (r ≪≫ baseChangeIso F f k)

theorem directFrame {t : T ⟶ B} (h : p ≫ f = t)
    (r : unit C ≅ (P f).obj (markedCotangent F k)) :
    chartSection F f p k r ≪≫ stableMarkedCotangent_iso (directMap F f p h) k =
      pathFrame p f t h r ≪≫ baseChangeIso F t k := by
  subst t
  rw [directMap,eqToHom_refl,Category.comp_id,chartSection,induced_composition]
  apply Iso.ext
  simp [pathFrame, Scheme.Modules.pullbackCongr]

theorem cancel_comparison {Y L M N : T.Modules} (r : Y ≅ M) (s : Y ≅ N)
    (a : M ≅ N) (b : M ≅ L) (c : N ≅ L) (h : a ≪≫ c = b) :
    (r ≪≫ a) ≪≫ s.symm = (r ≪≫ b) ≪≫ (s ≪≫ c).symm := by
  subst b
  simp [Iso.trans_assoc]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
