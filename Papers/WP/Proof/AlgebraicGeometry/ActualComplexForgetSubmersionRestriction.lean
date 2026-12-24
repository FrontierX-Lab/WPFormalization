import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSubmersionParameter
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDropStableOpen

/-! Smoothness of the comparison over every open where contraction is unnecessary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Submersion

open SepTree.Cutting

def changeLeft {S T W : Scheme.{0}} {p : S ⟶ k} {q : T ⟶ k}
    {G A : StableMarkedCurveFamily S g n} {B : StableMarkedCurveFamily T g n}
    (C : MarkedChartSpan p q A B W)
    (f : G.prestable.curve ⟶ A.prestable.curve) [IsIso f]
    (hf : f ≫ A.prestable.projection = G.prestable.projection)
    (hm : ∀ t, G.prestable.marks t ≫ f = A.prestable.marks t) :
    MarkedChartSpan p q G B W where
  curve := C.curve
  projection := C.projection
  left := C.left
  right := C.right
  comm := C.comm
  toLeft := C.toLeft ≫ inv f
  toRight := C.toRight
  leftCart := by
    have h : IsPullback (inv f) A.prestable.projection G.prestable.projection (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [← hf, IsIso.inv_hom_id_assoc, Category.comp_id]⟩
    simpa only [Category.comp_id] using C.leftCart.paste_horiz h
  rightCart := C.rightCart
  marks := C.marks
  section_eq := C.section_eq
  leftMarks t := by rw [← Category.assoc, C.leftMarks, ← hm,
    Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rightMarks := C.rightMarks

def keep : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, fun _ _ h => Fin.succ_inj.mp h⟩

variable {A : Family g (n + 1)} {B : Family g n} (D : Drop A.family)
    {W U : Scheme.{0}} (C : MarkedChartSpan A.ground B.ground D.old B.family W)
    (u : U ⟶ A.base) [IsOpenImmersion u]

set_option maxHeartbeats 900000 in
-- Compare the selected markings through two pullbacks and the contraction isomorphism.
theorem smooth_restrict (ha : Chart A) (hb : Chart B) (ht : Etale C.left)
    (hs : ∀ z : U, Keeps A.family.prestable (u z)) :
    Smooth (pullback.fst C.left u ≫ C.right) := by
  obtain ⟨σ,hσ⟩ := SelectedChart.exists_perm (keep (n := n)) Fin.castSuccEmb
  let T := restrict A u
  let R := SelectedChart.relabel T σ
  have hT : SelectedChart.StaysStable keep T.family := by
    intro K _ _ y
    apply (SelectedChart.at_pullback_iff keep A.family u y).mpr
    exact hs (y (IsLocalRing.closedPoint K)) K (y ≫ u) rfl
  have hR : SelectedChart.StaysStable Fin.castSuccEmb R.family :=
    SelectedChart.stable_relabel σ hσ hT
  let G := actualStableSelectedMarks Fin.castSuccEmb R.family hR
  let L := (C.flip.restrictRight u).flip
  let f := fibreMap u D.c D.over_base
  let _ : IsIso f := D.isIsoOn u hs
  have hf : f ≫ (cartesianStableFamily D.old u).prestable.projection = G.prestable.projection :=
    fibreMap_snd u D.c D.over_base
  have hm : ∀ t, G.prestable.marks t ≫ f = (cartesianStableFamily D.old u).prestable.marks t := by
    intro t
    change T.family.prestable.marks (σ (Fin.castSuccEmb t)) ≫ f = _
    rw [hσ]
    exact (Tail.fibre_mark (F := A.family) (G := D.old) D.over_base (D.marks t).symm u).symm
  let E := changeLeft (G := G) L f hf hm
  have hE : Etale E.left := inferInstanceAs (Etale (pullback.snd C.left u))
  have hA : Chart T := ha.restrict u
  exact smooth_chart (hA.relabel σ) hb hR E hE

end Submersion

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
