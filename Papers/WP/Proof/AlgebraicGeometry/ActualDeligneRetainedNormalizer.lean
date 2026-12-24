import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedConormalTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedLogEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedFrameTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedPullbackFrames

/-! The correction factor in a specified frame of the marked cotangent. -/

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
local notation "Q" => Fresh.coverOf G
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C G)

namespace Chart

variable {F G k} (x : Chart F k) (y : Chart G k)
    (f : G.prestable.curve ⟶ F.prestable.curve) (t : pt D ⟶ pt R)
    (he : sectionAt G k ≫ f = t ≫ sectionAt F k)
    (l : y.U.val ≤ f ⁻¹ᵁ x.U.val)

open WP.Geometry.IntrinsicConormalMatching.Coherence

local notation "Ψ" => markedCotangent

def psiUnit (r : unit (pt R) ≅ Ψ F k) : Rˣ :=
  Sections.vectorUnit (P := markedCotangent F k) r x.psiFrame

def normalizer (r : unit (pt R) ≅ Ψ F k) : Rˣ :=
  x.scale ^ 2 * x.psiUnit r

theorem psi_transport (w : y.valuesˣ) (hw : f.appLE _ _ l x.t = y.t * (w : y.values))
    (b : (Scheme.Modules.pullback t).obj (Ψ F k) ≅ Ψ G k)
    (hb : b.hom = conormalMap σ τ f t he)
    (u : unit (pt R) ≅ Ψ F k) (v : unit (pt D) ≅ Ψ G k) :
    Units.map (Spec.preimage t).hom.toMonoidHom (x.psiUnit u) * y.image w =
      Units.map (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom.toMonoidHom
        (unitIsoCoefficient (framePullback t u ≪≫ b ≪≫ v.symm)) * y.psiUnit v := by
  let z := x.psiFrame.symm 1
  have hz : z = x.psiRead.symm 1 := by
    apply x.psiRead.injective
    rw [Equiv.apply_symm_apply]
    change (Scheme.ΓSpecIso (CommRingCat.of R)).hom (x.psiFrame (x.psiFrame.symm 1)) = 1
    rw [LinearEquiv.apply_symm_apply, map_one]
  have hp := x.conormal_factor y f t he l w hw
  rw [← hb, ← hz] at hp
  have ht := vector_transport t b u v x.psiFrame y.psiFrame z (x.psiFrame.apply_symm_apply _)
  apply Units.ext
  rw [Units.val_mul, ← hp]
  exact ht

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
