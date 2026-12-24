import Papers.WP.Proof.External.Classical.ActualFramedProjectionMap

/-! The projection formula for a framed line and any scheme morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

variable (f : T ⟶ W) (N : T.Modules)

set_option maxRecDepth 4000 in
-- Reconcile the section types before and after forgetting the module structure.
set_option maxHeartbeats 1250000 in
-- Restrict to a basis of opens trivializing L, reflecting isomorphisms back from sheaves.
theorem projectionMap_isIso (hl : HasUnitFrames L) : IsIso (projectionMap f L N) := by
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hl.affine_cover
  let D := {p : W × W.Opens // p.2 ≤ O p.1}
  let B (k : D) := k.val.2
  have hb : Opens.IsBasis (Set.range B) := by
    rw [Opens.isBasis_iff_nbhd]
    intro V x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (ho.symm ▸ Opens.mem_top x)
    exact ⟨V ⊓ O i, ⟨⟨(i, V ⊓ O i), inf_le_right⟩, rfl⟩, ⟨hx, hi⟩, inf_le_left⟩
  let p := projectionMap f L N
  let F := SheafOfModules.toSheaf W.ringCatSheaf
  have hp : IsIso (F.map p) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hb
    intro k
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let a := frameCoefficientEquiv W L ((Scheme.Modules.pushforward f).obj N) (e k.val.1)
      k.property
    let b := frameCoefficientEquiv T ((Scheme.Modules.pullback f).obj L) N
      (pulledFrame W L (e k.val.1) f) ((Opens.map f.base).map (homOfLE k.property)).le
    have h (s : HomSection W L ((Scheme.Modules.pushforward f).obj N) (B k)) :
        b (p.app (B k) s) = a s := projectionMap_frame f L N (e k.val.1) k.property s
    constructor
    · intro s t hst
      exact a.injective ((h s).symm.trans ((congrArg b hst).trans (h t)))
    · intro z
      exact ⟨a.symm (b z), b.injective ((h _).trans (a.apply_symm_apply _))⟩
  have hq : IsIso ((Scheme.Modules.toPresheaf W).map p) := by
    change IsIso ((sheafToPresheaf _ AddCommGrpCat).map (F.map p))
    infer_instance
  exact isIso_of_reflects_iso p (Scheme.Modules.toPresheaf W)

/-- Negative twists represented by dual internal Hom commute with direct image. -/
theorem stepProjection (hl : HasUnitFrames L) : Nonempty (
    (lineStep L).obj ((Scheme.Modules.pushforward f).obj N) ≅
      (Scheme.Modules.pushforward f).obj
        ((lineStep ((Scheme.Modules.pullback f).obj L)).obj N)) := by
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hl.affine_cover
  let _ := projectionMap_isIso f N hl.dual
  let _ := comparison_isIso_of_unit_frames W L (unit W) f O ho e
  let hd : (Scheme.Modules.pullback f).obj (lineDual L) ≅
      lineDual ((Scheme.Modules.pullback f).obj L) :=
    asIso (comparison f L (unit W)) ≪≫ homIso T (Iso.refl _) (unitPullbackIso f)
  exact ⟨asIso (projectionMap f (lineDual L) N) ≪≫
    (Scheme.Modules.pushforward f).mapIso (homIso T hd (Iso.refl _))⟩

end Bivariate
end WP.NefFoundations
