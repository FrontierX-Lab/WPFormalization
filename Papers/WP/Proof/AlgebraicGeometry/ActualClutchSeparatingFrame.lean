import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingCotangent

/-! The chart comparison coefficient computed via a common Cartesian domain. -/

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

namespace Cartesian

variable {X : StableMarkedCurveFamily S g n}
    {Y : StableMarkedCurveFamily T g n} {Z : StableMarkedCurveFamily U g n}
    {f : S ⟶ T} {q : S ⟶ U} (u : Cartesian f X Y) (v : Cartesian q X Z)
    (t : Fin n) (r : unit T ≅ markedCotangent Y t) (s : unit U ≅ markedCotangent Z t)

def transport : unit S ≅ markedCotangent X t :=
  inducedFrame Y f t r ≪≫ stableMarkedCotangent_iso u.compare.symm t

theorem transport_hom :
    (u.transport t r).hom = (framePullback f r).hom ≫ u.pullLine t := by
  simp only [transport,Iso.trans_hom,inducedFrame,stableMarkedCotangent_iso,
    asIso_hom,Iso.symm_hom,Iso.app_inv,Category.assoc (obj := S.Modules)]
  unfold stableMarkedCotangent_baseChangeMap markedCotangent
  rw [conormal_post]
  have he : u.compare.symm.iso.inv ≫ pullback.fst Y.prestable.projection f = u.total :=
    u.square.isoPullback_hom_fst
  rw [Forget.Derivative.align he]
  rfl

def across : cartesianStableFamily Y f ⟶ cartesianStableFamily Z q :=
  u.compare.symm ≫ v.compare

theorem transition :
    markedCotangentTransition (u.across v) t r s =
      unitIsoCoefficient (u.transport t r ≪≫ (v.transport t s).symm) := by
  rw [transition_induced]
  apply congrArg unitIsoCoefficient
  have he : u.across v ≫ v.compare.symm = u.compare.symm := by
    rw [across,Category.assoc,show v.compare ≫ v.compare.symm = 𝟙 _ from
      MarkedFamilyIso.ext_iso (Iso.ext v.compare.iso.hom_inv_id),Category.comp_id]
  apply Iso.ext
  apply (cancel_mono (v.transport t s).hom).mp
  simp only [transport,Iso.trans_hom,Iso.symm_hom,Iso.trans_inv,Category.assoc (obj := S.Modules),
    Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← Iso.trans_hom,cotangent_comp,he]

end Cartesian

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
