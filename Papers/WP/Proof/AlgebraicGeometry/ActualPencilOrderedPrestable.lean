import Papers.WP.Proof.AlgebraicGeometry.ActualPencilTableField
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPrestableFamily

/-! Ordered prestable families of fixed genus, including the case of no marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open PencilLift


namespace Pointed

variable (m r n : ℕ)
local notation "W" => pointedOpen m r n
local notation "P" => proj m r n

theorem field_conditions (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ (W).toScheme) :
    ConnectedSpace ↥(pullback (P) y) ∧ IsReduced (pullback (P) y) ∧
      PrestableFieldFibre (pullback.snd (P) y) r := by
  have h := (IsPullback.of_hasPullback (P) y).paste_horiz (model_square m r n)
  obtain ⟨_, ⟨B⟩⟩ := field_frame h
  exact B.field_conditions (nodal m r n K y)

def prestable : PointedPrestableFamily (W).toScheme r n where
  curve := total m r n
  projection := (P)
  proper := proper m r n
  flat := flat m r n
  lfp := lfp m r n
  connected := ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr
    fun K _ y => (field_conditions m r n K y).1⟩
  reduced := geometricallyReduced_of_actualNodalFieldFibres (P) (nodal m r n)
  geometricFibres := fun K _ y => (field_conditions m r n K y).2.2
  marks := mark m r n
  section_eq := section_eq m r n
  disjoint := disjoint m r n
  smoothMarks := smooth m r n

end Pointed

variable {g n : ℕ}
local notation "U" => Spec (CommRingCat.of ℂ)

theorem exists_prestableFibre (F : StableMarkedCurveFamily U g n) (hr : 2 < 2 * g + n) :
    ∃ (m : ℕ) (b : U ⟶ (pointedOpen m g n).toScheme)
      (v : F.prestable.curve ⟶ (Pointed.prestable m g n).curve),
      b ≫ (pointedOpen m g n).ι ≫ orderedMap m g n = 𝟙 U ∧
      IsPullback v F.prestable.projection (Pointed.prestable m g n).projection b ∧
      ∀ i, F.prestable.marks i ≫ v = b ≫ (Pointed.prestable m g n).marks i := by
  obtain ⟨m,r,b,v,hb,hv,hm⟩ := exists_pointedFibre F hr
  let H := F.prestable
  let e := asIso (pullback.fst H.projection (𝟙 U))
  have he : e.hom ≫ H.projection = pullback.snd H.projection (𝟙 U) :=
    pullback.condition.trans (Category.comp_id _)
  have h := prestableFieldFibre_of_iso ((Pointed.prestable m r n).geometricFibres ℂ b)
    hv.isoPullback hv.isoPullback_hom_snd
  have eq : r = g := (prestableFieldFibre_of_iso h e he).genus.symm.trans
    (H.geometricFibres ℂ (𝟙 U)).genus
  subst r
  exact ⟨m,b,v,hb,hv,hm⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
