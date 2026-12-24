import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneConormalAdjoint
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedCotangentTransition

/-! Evaluating an equation in the genuine marked cotangent, by the actual adjunction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

open WP.AlgebraicGeometry.CurveGenus
open ArbitraryLogarithmic Coefficients

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

local notation "O" => coverOf (old F h)
local notation "P" => coverOf F
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C (old F h))
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "ι" => inclusionLine F h

namespace Chart

variable {F h} (c : Chart F h)

open ConormalFrame

local notation "S" => Spec (CommRingCat.of R)
local notation "Ψ" => markedCotangent F (Fin.last n)
local notation "res" => openCoefficientRestriction

open Sections

theorem read_section {V : F.prestable.curve.affineOpens}
    (k : V ≤ c.U) (hV : ⊤ ≤ last F ⁻¹ᵁ V.val)
    (s : Γ(ideal (last F),V.val)) (w : Γ(F.prestable.curve,V.val))
    (hw : (show Γ(F.prestable.curve,V.val) from (inclusion (last F)).app V.val s) =
      res (show V.val ≤ c.U.val from k) c.t * w) :
    c.psiRead (send (last F) (𝟙 _) hV s) =
      actualMarkedOpenEvaluation (last F) V.val hV w := by
  let l : V.val ≤ c.U.val := k
  let a := (atMark c).a
  let z := actualOpenFrameSections (atMark c).e l s
  have he : res l a.val * z = w := by
    have h₁ := ((atMark c).read V.val l s).symm.trans hw
    rw [map_mul, mul_assoc] at h₁
    exact c.smaller_regular k h₁
  let e := actualRankOneFrame_pullback (opens F) (frames F) (last F)
    (Iso.refl Ψ) (covers F) (index c)
  have h₂ := actualRankOneFrame_pullback_sections (opens F) (frames F) (last F)
    (Iso.refl Ψ) (covers F) (i := index c) l s
  let η := ((((Scheme.Modules.pullbackPushforwardAdjunction (last F)).homEquiv _ _)
    (Iso.refl Ψ).hom).val.app (op V.val) s)
  have h₃ := actualOpenFrameSections_restrict e ((last F).preimage_mono l) hV η
  unfold e η at h₃
  rw [h₂] at h₃
  have h₄ : evaluate (opens F) (frames F) (covers F) (last F) (Iso.refl Ψ)
      (i := index c) c.contains.ge (send (last F) (𝟙 _) hV s) =
      actualMarkedOpenEvaluation (last F) V.val hV z :=
    congrArg ((Scheme.ΓSpecIso (CommRingCat.of R)).hom) h₃
  rw [psiRead_eq,h₄,← he,map_mul,evaluation_restrict]

def generator : Γ(ideal (last F), c.U.val) :=
  (actualOpenFrameSections (atMark c).e le_rfl).symm (↑((atMark c).a⁻¹))

theorem generator_value :
    (show Γ(F.prestable.curve,c.U.val) from (inclusion (last F)).app c.U.val c.generator) =
      c.t := by
  rw [(atMark c).read c.U.val le_rfl, openCoefficientRestriction_refl, RingHom.id_apply,
    generator, LinearEquiv.apply_symm_apply, mul_assoc, Units.mul_inv, mul_one]

theorem generator_read :
    send (last F) (𝟙 _) c.contains.ge c.generator = c.psiRead.symm 1 := by
  apply c.psiRead.injective
  rw [Equiv.apply_symm_apply]
  have he := c.read_section (le_refl c.U) c.contains.ge c.generator 1 (by
    rw [generator_value, openCoefficientRestriction_refl, RingHom.id_apply, mul_one])
  exact he.trans (map_one _)

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
