import Papers.WP.Proof.External.Classical.ActualInterpolationFromAffineChart

/-! Ground-algebra generation in a chart of the original pencil. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


open WP.Geometry.ModuleHomSheaf.LineFrame

variable {T : Scheme.{0}} {L : T.Modules} {U : T.Opens}
    (e : (lineDual L).over U ≅ (unit T).over U)

local notation "P" => powerStep L
local notation "N" => lineStep L

open WP.Geometry

variable {K : Type} [Field K] (q : T ⟶ Spec (CommRingCat.of K))

private theorem constant_ratio (p : lineDual L ⟶ unit T) (hp : p.over U = e.hom) (a : K) :
    affineGroundConstants q U a ∈ Set.range (chartRatio e) := by
  let x := GroundSections.constants q a
  let r := (actualGlobalUnitSectionEquiv (unit T)).symm x
  have ht : affineGroundConstants q ⊤ = GroundSections.constants q :=
    congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ w) q.appLE_eq_app
  have hr := affineGroundConstants_restrict q (show U ≤ ⊤ from le_top)
  rw [ht] at hr
  have h : Scheme.Modules.Hom.app r ⊤ (1 : Γ(T, ⊤)) = x :=
    (actualGlobalUnitSectionEquiv (unit T)).apply_symm_apply x
  let f := (homOfLE (show U ≤ ⊤ from le_top)).op
  refine ⟨p ≫ r, ?_⟩
  change unitSectionEquiv T (unit T) U (e.inv ≫ p.over U ≫ r.over U) = _
  rw [hp, Iso.inv_hom_id_assoc]
  change Scheme.Modules.Hom.app r U (1 : Γ(T, U)) = _
  refine Eq.trans ?_ (ConcreteCategory.congr_hom hr a)
  have hh := PresheafOfModules.naturality_apply r.val f (1 : Γ(T, ⊤))
  change Scheme.Modules.Hom.app r U (T.presheaf.map f (1 : Γ(T, ⊤))) =
    T.presheaf.map f (Scheme.Modules.Hom.app r ⊤ (1 : Γ(T, ⊤))) at hh
  rw [map_one, h] at hh
  exact hh

/-- A standard affine chart trivialized by one section, with all its
coordinates generated over the ground field by ratios of sections. -/
def GeneratedPencilChart (q : T ⟶ Spec (CommRingCat.of K)) (L : T.Modules) (U : T.Opens) : Prop :=
  IsAffineOpen U ∧
    ∃ (p : lineDual L ⟶ unit T) (e : (lineDual L).over U ≅ (unit T).over U), p.over U = e.hom ∧
      letI := (affineGroundConstants q U).hom.toAlgebra
      Algebra.adjoin K (Set.range (chartRatio e)) = ⊤

theorem GeneratedPencilChart.interpolates {q : T ⟶ Spec (CommRingCat.of K)}
    (h : GeneratedPencilChart q L U)
    {ι : Type} (O : ι → T.Opens) (hO : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))
    (C : SurfacePointCut q) (hc : Set.range C.i ⊆ (U : Set T)) :
    Interpolates q L (WP.Geometry.SectionConormal.evaluation C.i) := by
  obtain ⟨hu, p, d, hp, hg⟩ := h
  apply interpolation_of_affine_chart d C O hO F p hp hu hc
  let _ := (affineGroundConstants q U).hom.toAlgebra
  let S := Set.range (chartRatio d)
  apply top_unique
  intro x _
  have hx : x ∈ Algebra.adjoin K S := by
    unfold S
    rw [hg]
    trivial
  exact Algebra.adjoin_induction (p := fun z _ => z ∈ Subring.closure S)
    (fun _ hz => Subring.subset_closure hz)
    (fun a => Subring.subset_closure (constant_ratio d q p hp a))
    (fun _ _ _ _ => (Subring.closure S).add_mem)
    (fun _ _ _ _ => (Subring.closure S).mul_mem) hx

end WP.NefFoundations.NativeCuts
