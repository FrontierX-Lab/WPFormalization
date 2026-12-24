import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedChartChange
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedGenerator

/-! Read the cotangent at the omitted marking using the Cartier parameter. -/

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
    (F : StableMarkedCurveFamily (pt R) g (n + 1)) (j₀ : Fin (n + 1))


open WP.AlgebraicGeometry.CurveGenus Opposite Coefficients
open scoped nonZeroDivisors

namespace ConormalFrame

abbrev labels :=
  Σ U : F.prestable.curve.Opens,
    (ideal (sectionAt F j₀)).over U ≅ SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over U)

abbrev opens (i : labels F j₀) := i.1

def frames : Frames (ideal (sectionAt F j₀)) (opens F j₀) := fun i => i.2

theorem covers : iSup (opens F j₀) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨U,t,hx,ht,hr⟩ :=
    actualStableMarkedIdeal_effectiveCartier_over_any_base F j₀ x
  obtain ⟨e,_,_⟩ := exists_actualClosedIdealPrincipalFrameReadout (sectionAt F j₀) U t ht hr
  exact Opens.mem_iSup.mpr ⟨⟨U.val,e⟩,hx⟩

variable {F j₀} (c : Chart F j₀)

structure Readout where
  e : (ideal (sectionAt F j₀)).over c.U.val ≅
    SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over c.U.val)
  a : Γ(F.prestable.curve,c.U.val)ˣ
  read : ∀ (V : F.prestable.curve.Opens) (k : V ≤ c.U.val)
      (z : Γ(ideal (sectionAt F j₀),V)),
      (show Γ(F.prestable.curve,V) from (inclusion (sectionAt F j₀)).app V z) =
        openCoefficientRestriction k (c.t * a.val) * actualOpenFrameSections e k z

theorem readout : Nonempty (Readout c) := by
  obtain ⟨e,a,he⟩ := exists_actualClosedIdealPrincipalFrameReadout (sectionAt F j₀)
    c.U c.t c.equation (isRightRegular_iff_mem_nonZeroDivisorsRight.mp
      (c.regular.right_of_commute (fun _ => Commute.all _ _)))
  exact ⟨⟨e,a,he⟩⟩

def atMark := (readout c).some

def index : labels F j₀ := ⟨c.U.val, (atMark c).e⟩

end ConormalFrame

namespace Chart

variable {F j₀} (c : Chart F j₀)

open ConormalFrame

local notation "S" => Spec (CommRingCat.of R)
local notation "Ψ" => markedCotangent F j₀
local notation "res" => openCoefficientRestriction

def psiFrame : Γ(Ψ,⊤) ≃ₗ[Γ(S,⊤)] Γ(S,⊤) :=
  let f := (sectionAt F j₀).appLE c.U.val ⊤ c.contains.ge
  (along (opens F j₀) (frames F j₀) (covers F j₀) (sectionAt F j₀) (Iso.refl Ψ)
    (i := index c) c.contains.ge).trans
      (LinearEquiv.smulOfUnit (Units.map f.hom.toMonoidHom (atMark c).a))

def psiRead : Γ(Ψ,⊤) ≃ R :=
  c.psiFrame.toEquiv.trans
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.toEquiv

theorem psiRead_eq (z : Γ(Ψ,⊤)) :
    c.psiRead z = actualMarkedOpenEvaluation (sectionAt F j₀) c.U.val c.contains.ge (atMark c).a *
      evaluate (opens F j₀) (frames F j₀) (covers F j₀) (sectionAt F j₀) (Iso.refl Ψ)
        (i := index c) c.contains.ge z :=
  map_mul (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom _ _


theorem read_section {V : F.prestable.curve.affineOpens}
    (k : V ≤ c.U) (hV : ⊤ ≤ sectionAt F j₀ ⁻¹ᵁ V.val)
    (s : Γ(ideal (sectionAt F j₀),V.val)) (w : Γ(F.prestable.curve,V.val))
    (hw : (show Γ(F.prestable.curve,V.val) from (inclusion (sectionAt F j₀)).app V.val s) =
      res (show V.val ≤ c.U.val from k) c.t * w) :
    c.psiRead (send (sectionAt F j₀) (𝟙 _) hV s) =
      actualMarkedOpenEvaluation (sectionAt F j₀) V.val hV w := by
  let l : V.val ≤ c.U.val := k
  let a := (atMark c).a
  let z := actualOpenFrameSections (atMark c).e l s
  have he : res l a.val * z = w := by
    have h₁ := ((atMark c).read V.val l s).symm.trans hw
    rw [map_mul, mul_assoc] at h₁
    exact c.smaller_regular k h₁
  let e := actualRankOneFrame_pullback (opens F j₀) (frames F j₀) (sectionAt F j₀)
    (Iso.refl Ψ) (covers F j₀) (index c)
  have h₂ := actualRankOneFrame_pullback_sections (opens F j₀) (frames F j₀) (sectionAt F j₀)
    (Iso.refl Ψ) (covers F j₀) (i := index c) l s
  let η := ((((Scheme.Modules.pullbackPushforwardAdjunction (sectionAt F j₀)).homEquiv _ _)
    (Iso.refl Ψ).hom).val.app (op V.val) s)
  have h₃ := actualOpenFrameSections_restrict e ((sectionAt F j₀).preimage_mono l) hV η
  unfold e η at h₃
  rw [h₂] at h₃
  have h₄ : evaluate (opens F j₀) (frames F j₀) (covers F j₀) (sectionAt F j₀) (Iso.refl Ψ)
      (i := index c) c.contains.ge (send (sectionAt F j₀) (𝟙 _) hV s) =
      actualMarkedOpenEvaluation (sectionAt F j₀) V.val hV z :=
    congrArg ((Scheme.ΓSpecIso (CommRingCat.of R)).hom) h₃
  rw [psiRead_eq,h₄,← he,map_mul,evaluation_restrict]

def generator : Γ(ideal (sectionAt F j₀), c.U.val) :=
  (actualOpenFrameSections (atMark c).e le_rfl).symm (↑((atMark c).a⁻¹))

theorem generator_value :
    (show Γ(F.prestable.curve,c.U.val) from (inclusion (sectionAt F j₀)).app c.U.val c.generator) =
      c.t := by
  rw [(atMark c).read c.U.val le_rfl, openCoefficientRestriction_refl, RingHom.id_apply,
    generator, LinearEquiv.apply_symm_apply, mul_assoc, Units.mul_inv, mul_one]

theorem generator_read :
    send (sectionAt F j₀) (𝟙 _) c.contains.ge c.generator = c.psiRead.symm 1 := by
  apply c.psiRead.injective
  rw [Equiv.apply_symm_apply]
  have he := c.read_section (le_refl c.U) c.contains.ge c.generator 1 (by
    rw [generator_value, openCoefficientRestriction_refl, RingHom.id_apply, mul_one])
  exact he.trans (map_one _)

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
