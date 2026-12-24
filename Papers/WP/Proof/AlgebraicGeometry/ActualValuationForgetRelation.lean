import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetFirst

/-! Fibrewise contraction of a component through the first mark allows descent. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open Detach
variable {S X Y T : Scheme.{0}} {K : Type} [Field K] {p : X ⟶ S} {q : Y ⟶ S}
    {c : X ⟶ Y} {a : S ⟶ X}

def Relation (d : X ⟶ Y) (m : pt K ⟶ X) : Prop :=
  ∀ x z : X, d x = d z → x = z ∨ ∃ C : Set X,
    IsIrreducible C ∧ m (IsLocalRing.closedPoint K) ∈ C ∧ x ∈ C ∧ z ∈ C

theorem factor (hc : c ≫ q = p) (ha : a ≫ p = 𝟙 _)
    (hh : ∀ (L : Type) [Field L] [IsAlgClosed L] (y : pt L ⟶ S),
      Relation (fibreMap y c hc) (sec y ha))
    (f : X ⟶ T) (hf : Constant p a f) :
    ∀ x z : X, c x = c z → f x = f z := by
  apply compare hc f
  intro L _ _ y u v hu hv he
  let o := IsLocalRing.closedPoint L
  let l := pullback.lift u (𝟙 _) (hu.trans (Category.id_comp _).symm)
  let r := pullback.lift v (𝟙 _) (hv.trans (Category.id_comp _).symm)
  have hl : l ≫ pullback.fst p y = u := pullback.lift_fst _ _ _
  have hr : r ≫ pullback.fst p y = v := pullback.lift_fst _ _ _
  have h : l ≫ fibreMap y c hc = r ≫ fibreMap y c hc := by
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,fibreMap_fst,← Category.assoc l,hl,
        ← Category.assoc r,hr,he]
    rw [Category.assoc,Category.assoc,fibreMap_snd]
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  let i := pullback.fst p y
  have hl' : i (l o) = u o := congrArg (fun d => d o) hl
  have hr' : i (r o) = v o := congrArg (fun d => d o) hr
  change f (u o) = f (v o)
  rcases hh L y (l o) (r o) (congrArg (fun d => d o) h) with e|⟨C,hC,hm,hx,hz⟩
  · rw [← hl',← hr',e]
  have hm' : a (y o) ∈ i '' C :=
    ⟨_,hm,congrArg (fun d => d o) (sec_fst y ha)⟩
  have hi : ∀ x ∈ i '' C, p x = y o := by
    rintro _ ⟨t,_,rfl⟩
    change (pullback.fst p y ≫ p) t = _
    rw [pullback.condition,Scheme.Hom.comp_apply,Subsingleton.elim (pullback.snd p y t) o]
  have hconst := hf (y o) (i '' C) (hC.image i i.continuous.continuousOn) hm' hi
  exact (hconst _ ⟨_,hx,hl'⟩).trans (hconst _ ⟨_,hz,hr'⟩).symm

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
