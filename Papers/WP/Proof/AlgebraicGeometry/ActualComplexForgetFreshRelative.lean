import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetConormalBefore

/-! A formula for the actual scalar intrinsic to the geometric fibre. -/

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

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)


open WP.Geometry.ModuleHomSheaf.UnitPullback Position
open Deligne.Adjunction

local notation "Pbk" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase


variable {hr : 2 < 2 * g + n} {C : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] (B : Lift hr C)
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)

def relative : conormal B.point ⟶ markedCotangent B.source 0 :=
  (Scheme.Modules.pullbackId k).inv.app (conormal B.point) ≫
    conormalMap B.point (B.source.prestable.marks 0) B.contract (𝟙 _) (Category.id_comp _).symm

theorem relative_formula :
    derivative B s ≫ (Deligne.pulledFrame B.A.family B.x 0 s).hom =
      (pointAdjunction C B.point B.section_eq).inv ≫ relative B := by
  let σ := mark hr B.A
  let τ := B.A.family.prestable.marks 0
  let η := B.source.prestable.marks 0
  let c := (drop hr B.A).c
  let H := conormalMap σ B.point B.previous B.x B.marked_square.w
  have hf : η ≫ B.origin = B.x ≫ τ :=
    cartesianMarks_fst _ _ _ B.A.family.prestable.section_eq 0
  have h : (Pbk B.x).map ((Scheme.Modules.pullbackId B.A.base).inv.app (conormal σ)) ≫
      (Pbk B.x).map (conormalMap σ τ c (𝟙 _) (Category.id_comp _).symm) ≫
      conormalMap τ η B.origin B.x hf = H ≫ relative B := by
    rw [before,relative]
    unfold H
    rw [conormal_post,Derivative.align B.square.w]
  rw [← cancel_epi (oldIso B).hom,derivative,Omega.value]
  rw [Category.assoc (oldIso B).inv,Category.assoc, (oldIso B).hom_inv_id_assoc]
  change (Pbk B.x).map (change hr s) ≫ (unitPullbackIso B.x).hom ≫
      (unitPullbackIso B.x).inv ≫ (Pbk B.x).map s.hom ≫
      conormalMap τ η B.origin B.x hf =
    (H ≫ (pointAdjunction C B.point B.section_eq).hom) ≫ _
  rw [Iso.hom_inv_id_assoc,Category.assoc,Iso.hom_inv_id_assoc,← h,change,Functor.map_comp,
    Functor.map_comp,Category.assoc,Category.assoc,← Functor.map_comp_assoc (Pbk B.x) s.inv s.hom,
    Iso.inv_hom_id,
    CategoryTheory.Functor.map_id,Category.id_comp]

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
