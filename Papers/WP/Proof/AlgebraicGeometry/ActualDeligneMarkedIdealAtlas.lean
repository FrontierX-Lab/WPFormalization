import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshOverlapUnits
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedIdealPrincipalFrameReadout

/-! A frame atlas for the actual marked ideal and its Cartier readout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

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

namespace ConormalFrame

abbrev labels :=
  Σ U : F.prestable.curve.Opens,
    (ideal (last F)).over U ≅ SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over U)

abbrev opens (i : labels F) := i.1

def frames : Frames (ideal (last F)) (opens F) := fun i => i.2

theorem covers : iSup (opens F) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨U,t,hx,ht,hr⟩ :=
    actualStableMarkedIdeal_effectiveCartier_over_any_base F (Fin.last n) x
  obtain ⟨e,_,_⟩ := exists_actualClosedIdealPrincipalFrameReadout (last F) U t ht hr
  exact Opens.mem_iSup.mpr ⟨⟨U.val,e⟩,hx⟩

variable {F h} (c : Chart F h)

structure Readout where
  e : (ideal (last F)).over c.U.val ≅
    SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over c.U.val)
  a : Γ(F.prestable.curve,c.U.val)ˣ
  read : ∀ (V : F.prestable.curve.Opens) (k : V ≤ c.U.val)
      (z : Γ(ideal (last F),V)),
      (show Γ(F.prestable.curve,V) from (inclusion (last F)).app V z) =
        openCoefficientRestriction k (c.t * a.val) * actualOpenFrameSections e k z

theorem readout : Nonempty (Readout c) := by
  obtain ⟨e,a,he⟩ := exists_actualClosedIdealPrincipalFrameReadout (last F)
    c.U c.t c.equation (isRightRegular_iff_mem_nonZeroDivisorsRight.mp
      (c.regular.right_of_commute (fun _ => Commute.all _ _)))
  exact ⟨⟨e,a,he⟩⟩

def atMark := (readout c).some

def index : labels F := ⟨c.U.val, (atMark c).e⟩

end ConormalFrame

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
