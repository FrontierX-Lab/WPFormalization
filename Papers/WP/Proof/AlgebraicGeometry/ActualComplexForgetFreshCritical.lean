import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSectionTest

/-! The fresh conormal test is invariant under chart comparisons. -/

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

attribute [local instance] PointedPrestableFamily.proper

variable {S T U C D V W : Scheme.{0}}

theorem tested (x : T ⟶ S) {σ : S ⟶ C} {τ : S ⟶ D} {c : D ⟶ C}
    (h : τ ≫ c = σ) {σ' : U ⟶ V} {τ' : U ⟶ W} {c' : W ⟶ V}
    (h' : τ' ≫ c' = σ') (u : C ⟶ V) (v : D ⟶ W) (b : S ⟶ U)
    (hu : σ ≫ u = b ≫ σ') (hv : τ ≫ v = b ≫ τ') (he : c ≫ u = v ≫ c')
    (hi : IsIso ((Scheme.Modules.pullback x).map (conormalMap σ' σ u b hu)))
    (hj : IsIso (conormalMap τ' τ v b hv)) :
    Vanishes x h ↔ Vanishes (x ≫ b) h' := by
  have h₁ := post_test σ' σ τ u b hu c (h.trans (Category.id_comp _).symm) x hi
  have h₂ := pre σ' τ' τ c' (h'.trans (Category.id_comp _).symm) v b hv x hj
  rw [Derivative.align he] at h₁
  exact h₁.symm.trans h₂

def critical {A : StableMarkedCurveFamily S g (n + 1)} (d : Drop A) (x : T ⟶ S) : Prop :=
  Vanishes x (show A.prestable.marks 0 ≫ d.c = A.prestable.marks 0 ≫ d.c from rfl)

theorem fresh_natural {R : Type} [CommRing R] [IsLocalRing R]
    (hr : 2 < 2 * g + n) {A B : Family g (n + 1)}
    [IsAffine A.base] [IsReduced A.base] [IsAffine B.base] [IsReduced B.base]
    [IsLocallyNoetherian A.base] (a : A ⟶ B) (x : aff R ⟶ A.base) :
    critical (drop hr A) x ↔ critical (drop hr B) (x ≫ a.baseMap) := by
  let d := drop hr A
  let e := drop hr B
  obtain ⟨w,hw,he⟩ := (stableSystem hr).map a
  have hm : (A.family.prestable.marks 0 ≫ d.c) ≫ w =
      a.baseMap ≫ B.family.prestable.marks 0 ≫ e.c := by
    rw [Category.assoc,he,← Category.assoc,a.marks,Category.assoc]
  have hs {X : Scheme.{0}} (G : StableMarkedCurveFamily X g (n + 1)) (f : Drop G) :
      (G.prestable.marks 0 ≫ f.c) ≫ f.old.prestable.projection = 𝟙 _ := by
    rw [Category.assoc,f.over_base,G.prestable.section_eq]
  have hi := section_test _ _ _ _ _ _ (hs B.family e) (hs A.family d) hw hm x
  exact tested x (show A.family.prestable.marks 0 ≫ d.c = _ from rfl)
    (show B.family.prestable.marks 0 ≫ e.c = _ from rfl) w _ a.baseMap hm
    (a.marks 0) he hi (cartesian_iso A.family B.family _ _ a.square _ (a.marks 0))

theorem fresh_modification {R : Type} [CommRing R] [Algebra ℂ R] [IsDomain R] [ValuationRing R]
    [IsLocallyNoetherian (aff R)] {E : StableMarkedCurveFamily (aff R) g n}
    {t : Fin n} {a : aff R ⟶ E.prestable.curve} (L : Collision E t a)
    (ha : a ≫ E.prestable.projection = 𝟙 _)
    (he : a (IsLocalRing.closedPoint R) = E.prestable.marks t (IsLocalRing.closedPoint R))
    (d : Drop (Trait.modified L he)) (b : d.old ⟶ E) (hb : d.c ≫ b.iso.hom = L.D.down)
    (x : T ⟶ aff R) (hx : critical d x) : x ≫ a = x ≫ E.prestable.marks t := by
  let G := Trait.modified L he
  let _ := LocallyOfFiniteType.isLocallyNoetherian d.old.prestable.projection
  have h₁ : G.prestable.marks 0 ≫ L.D.down = a := by
    rw [show G.prestable.marks 0 = _ from Trait.fresh L he,L.last]
  have h₂ : (G.prestable.marks 0 ≫ d.c) ≫ b.iso.hom = a := by
    rw [Category.assoc,hb,h₁]
  have hi := open_iso _ ha _ _ h₂
  have hh := post _ _ _ _ _ _ d.c
    (show G.prestable.marks 0 ≫ d.c = 𝟙 _ ≫ (G.prestable.marks 0 ≫ d.c) from
      (Category.id_comp _).symm) x hi
  rw [Derivative.align hb] at hh
  have hv : Vanishes x h₁ := hh.mpr hx
  have hv' (τ : aff R ⟶ L.D.src) (h : τ = L.w (Fin.last n))
      (hτ : τ ≫ L.D.down = a) (h₀ : Vanishes x hτ) :
      Vanishes x L.last := by subst τ; exact h₀
  exact fresh_displacement L ha x (hv' _ (Trait.fresh L he) h₁ hv)

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
