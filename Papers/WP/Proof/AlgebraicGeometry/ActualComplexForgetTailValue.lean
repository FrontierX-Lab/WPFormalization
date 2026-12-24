import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailPoint

/-! The scalar on the original tail specializes to the intrinsic coefficient on every fibre. -/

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

namespace Tail

open Scheme.IdealSheafData

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {A B C D S T U V W X : Scheme.{0}}

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open SepTree.Cutting

variable {M : StableMarkedCurveFamily A g (n + 1)} {F : StableMarkedCurveFamily S g n}
    {t : Fin n} {p : Fin (n + 1)} {q : Fin 3}
    {v : S ⟶ k} {w : S ⟶ A} (H : Split F t (cartesianStableFamily three v)
      (cartesianStableFamily M w))
    {z : Point S} {y : Point A} (hz : z ≫ w = y) (hv : z ≫ v = 𝟙 k)

variable [IsReduced (cartesianStableFamily M w).prestable.curve]
    [IsReduced (cartesianStableFamily M y).prestable.curve]

set_option maxHeartbeats 1200000 in
-- Paste the two conormal squares on the original and the attached components.
theorem Split.evaluate_unit (h : OnTail t p q)
    (r : unit A ≅ markedCotangent M p) (b : unit k ≅ markedCotangent three q) :
    z.appTop (H.unitAt h r (inducedFrame three v q b)).val =
      ((H.evaluate hz hv).unitAt h r (inducedFrame three (𝟙 k) q b)).val := by
  apply unit_pull z _ _ _ _ (conormalMap _ _ (link hv) z (bridge_mark hv q))
  · simp only [inducedFrame,Iso.trans_hom,asIso_hom]
    unfold stableMarkedCotangent_baseChangeMap
    exact paste_frame_eq _ _ _ _ _ _ _ _ _ b (bridge_fst hv) hv _
  rw [Split.frame_eq,Split.frame_eq]
  exact paste_frame_eq _ _ _ _ _ _ _ _ _ r (H.evaluate_fst hz hv) hz _

theorem Split.evaluate_value (h : OnTail t p q)
    (r : unit A ≅ markedCotangent M p) (b : unit k ≅ markedCotangent three q) :
    complexPointEval z (H.unitAt h r (inducedFrame three v q b)).val =
    complexPointEval (𝟙 k) ((H.evaluate hz hv).unitAt h r (inducedFrame three (𝟙 k) q b)).val := by
  rw [← H.evaluate_unit hz hv,complexPointEval_comap,Category.id_comp]

theorem basis_exists (q : Fin 3) : Nonempty (unit k ≅ markedCotangent three q) := by
  let o := IsLocalRing.closedPoint ℂ
  obtain ⟨U,hU,ho,⟨u⟩⟩ := stableMarkedCotangent_locallyTrivial three q o
  let f := hU.fromSpec
  let _ : IsIso f := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    apply TopologicalSpace.Opens.ext
    change Set.range hU.fromSpec = Set.univ
    rw [hU.range_fromSpec]
    exact Set.eq_univ_of_forall fun x => (Subsingleton.elim o x) ▸ ho
  let e := (Scheme.Modules.pullbackComp (inv f) f).app (markedCotangent three q)
  let m := (Scheme.Modules.pullback (inv f)).mapIso u
  have a : (Scheme.Modules.pullback (inv f ≫ f)).obj (markedCotangent three q) ≅
      markedCotangent three q := by
    rw [IsIso.inv_hom_id]
    exact (Scheme.Modules.pullbackId _).app _
  exact ⟨(a.symm ≪≫ e.symm ≪≫ m ≪≫ WP.Geometry.GlobalConormal.unitPullbackIso (inv f)).symm⟩

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
