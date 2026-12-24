import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedChart
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedLogarithmicGenerator
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueEvaluation

/-! Evaluate the marked logarithmic line and normalize using its actual residue. -/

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

open WP.AlgebraicGeometry.CurveGenus Coefficients
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "P" => Fresh.coverOf F
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)

namespace Chart

variable {F k} (c : Chart F k)

def logRead : Γ((Scheme.Modules.pullback σ).obj (L F),⊤) ≃ R :=
  evaluate P A (C F).covers σ (Iso.refl _)
    (c.contains.ge.trans ((σ).preimage_mono c.hj))

def logGenerator : Γ(L F,c.U.val) :=
  (actualOpenFrameSections (A c.j) c.hj).symm 1

theorem logGenerator_read :
    send σ (𝟙 _) c.contains.ge c.logGenerator = c.logRead.symm 1 := by
  apply c.logRead.injective
  rw [Equiv.apply_symm_apply]
  unfold logRead
  rw [evaluate_image P A (C F).covers σ c.hj c.contains.ge c.logGenerator]
  unfold logGenerator
  rw [LinearEquiv.apply_symm_apply, map_one]

def scale : Rˣ :=
  markScale P A (C F).covers σ (residueUnit F k)
    (c.contains.ge.trans ((σ).preimage_mono c.hj))

theorem evaluate_scaled (z : Γ((Scheme.Modules.pullback σ).obj (L F),⊤)) :
    c.logRead z = (c.scale : R) *
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom ((residueUnit F k).hom.app ⊤ z) :=
  evaluate_residue P A (C F).covers σ (residueUnit F k)
    (c.contains.ge.trans ((σ).preimage_mono c.hj)) z

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
