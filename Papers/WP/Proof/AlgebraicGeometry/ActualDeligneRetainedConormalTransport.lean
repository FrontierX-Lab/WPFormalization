import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedConormalFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedJetTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneConormalTransportFactor

/-! The linear term in a Cartier parameter under a marked map. -/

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
    (l : y.U.val ≤ f ⁻¹ᵁ x.U.val)

theorem conormal_factor (u : y.valuesˣ)
    (hu : f.appLE _ _ l x.t = y.t * (u : y.values)) :
    y.psiRead (send t (conormalMap σ τ f t he) (U := ⊤) (V := ⊤) le_rfl (x.psiRead.symm 1)) =
      (y.image u : D) := by
  let β := beta σ τ f t he
  let s := send f β l x.generator
  have hs : (show Γ(G.prestable.curve,y.U.val) from (inclusion τ).app _ s) =
      y.t * (u : y.values) := by
    have hq := ideal_value σ τ f t he l x.generator
    exact hq.trans ((congrArg (f.appLE _ _ l) x.generator_value).trans hu)
  rw [← x.generator_read, conormal_value σ τ f t he l x.generator x.contains.ge y.contains.ge]
  have ht : (show Γ(G.prestable.curve,y.U.val) from (inclusion τ).app _ s) =
      openCoefficientRestriction (le_refl y.U.val) y.t * (u : y.values) := by
    rw [openCoefficientRestriction_refl,RingHom.id_apply]
    exact hs
  exact y.read_section (le_refl y.U) y.contains.ge s _ ht

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
