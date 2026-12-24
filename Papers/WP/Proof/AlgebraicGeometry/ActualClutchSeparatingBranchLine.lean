import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingBranch

/-! Action of an ordered comparison on the cotangent of a retained marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open Contract
variable {S T U : Scheme.{0}} {g h m n : ℕ}
    {A : StableMarkedCurveFamily S g (m + 1)} {B : StableMarkedCurveFamily S h (n + 1)}
    {C : StableMarkedCurveFamily T g (m + 1)} {D : StableMarkedCurveFamily T h (n + 1)}

open ComplexEtale WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.SectionConormal.BaseChange

variable {E : StableMarkedCurveFamily S g (m + 1)} {F : StableMarkedCurveFamily S h (n + 1)}
    (J : Join A B) (L : Join E F)
    [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]

theorem left_branch (u : A ⟶ E) (v : B ⟶ F) (t : Fin m) :
    stableMarkedCotangent_iso (branch J L u v) (t.castAdd n) ≪≫ L.leftIso t =
      J.leftIso t ≪≫ stableMarkedCotangent_iso u t.castSucc := by
  have he : L.i ≫ (branch J L u v).iso.inv = u.iso.inv ≫ J.i := by
    apply (cancel_mono (branch J L u v).iso.hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,branch_i,
      Iso.inv_hom_id_assoc]
  apply Iso.ext
  simp only [Join.leftIso,stableMarkedCotangent_iso,Iso.trans_hom,Iso.symm_hom,
    asIso_hom,Iso.app_inv,Category.assoc (obj := S.Modules)]
  unfold markedCotangent
  rw [conormal_post,conormal_post,Forget.Derivative.align he]

theorem right_branch (u : A ⟶ E) (v : B ⟶ F) (t : Fin n) :
    stableMarkedCotangent_iso (branch J L u v) (t.natAdd m) ≪≫ L.rightIso t =
      J.rightIso t ≪≫ stableMarkedCotangent_iso v t.castSucc := by
  have he : L.j ≫ (branch J L u v).iso.inv = v.iso.inv ≫ J.j := by
    apply (cancel_mono (branch J L u v).iso.hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,branch_j,
      Iso.inv_hom_id_assoc]
  apply Iso.ext
  simp only [Join.rightIso,stableMarkedCotangent_iso,Iso.trans_hom,Iso.symm_hom,
    asIso_hom,Iso.app_inv,Category.assoc (obj := S.Modules)]
  unfold markedCotangent
  rw [conormal_post,conormal_post,Forget.Derivative.align he]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
