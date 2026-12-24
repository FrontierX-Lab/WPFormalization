import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDisplacement
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCoefficientIdeal

/-! Naturality of vertical vanishing across arbitrary marked comparisons. -/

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

variable {A B S T : Scheme.{0}}

theorem cartesian_iso [IsAffine A] [IsLocallyNoetherian A]
    (F : StableMarkedCurveFamily A g n) (G : StableMarkedCurveFamily B g n)
    (a : F.prestable.curve ⟶ G.prestable.curve) (b : A ⟶ B)
    (H : IsPullback a F.prestable.projection G.prestable.projection b) (t : Fin n)
    (h : F.prestable.marks t ≫ a = b ≫ G.prestable.marks t) :
    IsIso (conormalMap (G.prestable.marks t) (F.prestable.marks t) a b h) := by
  let P := cartesianStableFamily G b
  let v := H.isoPullback.hom
  let _ := P.prestable.proper
  let _ := F.prestable.proper
  let _ := LocallyOfFiniteType.isLocallyNoetherian F.prestable.projection
  have hv : F.prestable.marks t ≫ v = P.prestable.marks t := by
    apply pullback.hom_ext
    · rw [Category.assoc,H.isoPullback_hom_fst,h]
      exact (cartesianMarks_fst _ _ _ G.prestable.section_eq _).symm
    rw [Category.assoc,H.isoPullback_hom_snd,F.prestable.section_eq]
    exact (P.prestable.section_eq t).symm
  let _ := open_iso _ (P.prestable.section_eq t) v _ hv
  have hm : P.prestable.marks t ≫ pullback.fst G.prestable.projection b =
      b ≫ G.prestable.marks t := cartesianMarks_fst _ b _ G.prestable.section_eq t
  have hh : IsIso (conormalMap (G.prestable.marks t) (P.prestable.marks t)
      (pullback.fst G.prestable.projection b) b hm) :=
    stableMarkedCotangent_baseChangeMap_isIso G b t
  rw [Derivative.align H.isoPullback_hom_fst.symm,← conormal_post _ _ _ _ _ hm _
    (hv.trans (Category.id_comp _).symm)]
  infer_instance

theorem natural (hr : 2 < 2 * g + n) {A B : Family g (n + 1)}
    [IsAffine A.base] [IsReduced A.base] [IsAffine B.base] [IsReduced B.base]
    (a : A ⟶ B) (t : Fin n) (x : T ⟶ A.base) :
    Vanishes x ((drop hr A).marks t) ↔ Vanishes (x ≫ a.baseMap) ((drop hr B).marks t) := by
  let D := drop hr A
  let E := drop hr B
  obtain ⟨w,hw,he⟩ := (stableSystem hr).map a
  have hm := compatible_marks a D E he t
  exact square x (D.marks t) (E.marks t) w _ a.baseMap hm (a.marks t.succ) he
    (cartesian_iso D.old E.old w _ hw t hm)
    (cartesian_iso A.family B.family _ _ a.square _ (a.marks t.succ))

theorem modification {R : Type} [CommRing R] [Algebra ℂ R] [IsDomain R] [ValuationRing R]
    [IsLocallyNoetherian (aff R)] {E : StableMarkedCurveFamily (aff R) g n}
    {t : Fin n} {a : aff R ⟶ E.prestable.curve} (L : Collision E t a)
    (he : a (IsLocalRing.closedPoint R) = E.prestable.marks t (IsLocalRing.closedPoint R))
    (D : Drop (Trait.modified L he)) (b : D.old ⟶ E) (hb : D.c ≫ b.iso.hom = L.D.down)
    (x : T ⟶ aff R) (hx : Vanishes x (D.marks t)) : x ≫ a = x ≫ E.prestable.marks t := by
  let G := Trait.modified L he
  let _ := E.prestable.proper
  let _ := D.old.prestable.proper
  let _ := LocallyOfFiniteType.isLocallyNoetherian D.old.prestable.projection
  have hi := open_iso _ (E.prestable.section_eq t) _ _ (b.marks t)
  have hm : G.prestable.marks t.succ ≫ L.D.down = E.prestable.marks t := by
    rw [show G.prestable.marks t.succ = _ from Trait.old L he t,L.old]
  have hh := post _ _ _ _ _ _ _ ((D.marks t).trans (Category.id_comp _).symm) x hi
  rw [Derivative.align hb] at hh
  have hv : Vanishes x hm := hh.mpr hx
  have hv' (τ : aff R ⟶ L.D.src) (h : τ = L.w t.castSucc)
      (hτ : τ ≫ L.D.down = E.prestable.marks t) (h₀ : Vanishes x hτ) :
      Vanishes x (L.old t) := by subst τ; exact h₀
  exact displacement L x (hv' _ (Trait.old L he t) hm hv)

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
