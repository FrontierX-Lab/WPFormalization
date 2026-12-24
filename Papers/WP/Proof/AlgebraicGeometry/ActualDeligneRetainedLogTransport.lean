import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedLogEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedJetTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueChartTransport

/-! The multiplier read on the marked section is the residue frame change. -/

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

open WP.AlgebraicGeometry.CurveGenus Coefficients
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "P" => Fresh.coverOf F
local notation "Q" => Fresh.coverOf G
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C G)

namespace Chart

variable {F G k} (x : Chart F k) (y : Chart G k)
    (f : G.prestable.curve ⟶ F.prestable.curve) (t : pt D ⟶ pt R)
    (he : sectionAt G k ≫ f = t ≫ sectionAt F k)
    (b : (Scheme.Modules.pullback f).obj (L F) ≅ L G)
    (l : y.U.val ≤ f ⁻¹ᵁ x.U.val)

def ratio : y.valuesˣ :=
  multiplier (X := F.prestable.curve) (Y := G.prestable.curve)
    (M := L F) (N := L G) P A f b (C F).covers Q B x.hj l y.hj

theorem log_factor :
    y.logRead
        (send t (induced σ τ f t he b.hom) (U := ⊤) (V := ⊤) le_rfl (x.logRead.symm 1)) =
      (y.image (x.ratio y f b l) : D) := by
  rw [← x.logGenerator_read, induced_value σ τ f t he l b.hom x.contains.ge y.contains.ge]
  let s := imageOf f b l x.logGenerator
  have hs := image_read P A f b (C F).covers Q B x.hj l y.hj x.logGenerator
  unfold Chart.logGenerator at hs
  rw [LinearEquiv.apply_symm_apply, map_one (f.appLE _ _ l).hom, mul_one] at hs
  exact (evaluate_image Q B (C G).covers τ y.hj y.contains.ge s).trans
    (congrArg (actualMarkedOpenEvaluation τ y.U.val y.contains.ge) hs)

theorem scale_transport
    (hr : induced σ τ f t he b.hom ≫ (residueUnit G k).hom =
      (Scheme.Modules.pullback t).map (residueUnit F k).hom ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso t).hom) :
    y.image (x.ratio y f b l) * Units.map (Spec.preimage t).hom.toMonoidHom x.scale =
      y.scale := by
  let m := induced σ τ f t he b.hom
  let z := x.logRead.symm 1
  let w := send t m (U := ⊤) (V := ⊤) le_rfl z
  have hx := x.evaluate_scaled z
  have hy := y.evaluate_scaled w
  have hz := maps_value t m (residueUnit F k).hom (residueUnit G k).hom hr z
  have hq : y.logRead w = (y.image (x.ratio y f b l) : D) := x.log_factor y f t he b l
  have hu : x.logRead z = 1 := x.logRead.apply_symm_apply _
  rw [hq, hz] at hy
  apply Units.ext
  change (y.image (x.ratio y f b l) : D) * Spec.preimage t (x.scale : R) = (y.scale : D)
  rw [hy, mul_assoc, ← map_mul, mul_comm _ (x.scale : R), ← hx, hu, map_one, mul_one]

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
