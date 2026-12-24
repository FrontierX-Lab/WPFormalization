import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.Subcanonical

/-! Recovering a represented subfunctor from a universal section and its natural coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits Opposite

universe v u v' u'

namespace WP.AlgebraicGeometry

variable {C : Type u} [Category.{v} C] {Y : C} (H : Cᵒᵖ ⥤ Type v)
    (r : H ⟶ yoneda.obj Y) (u : H.obj (op Y))

private abbrev readAt {T : C} (x : H.obj (op T)) : T ⟶ Y := r.app (op T) x

private theorem readAt_map {V T : C} (k : V ⟶ T) (x : H.obj (op T)) :
    readAt H r (H.map k.op x) = k ≫ readAt H r x :=
  r.naturality_apply k.op x

variable (h : ∀ (T : C) (x : H.obj (op T)), H.map (readAt H r x).op u = x)

include h in
private theorem readAt_fixed {T : C} (x : H.obj (op T)) :
    readAt H r x ≫ readAt H r u = readAt H r x ≫ 𝟙 Y := by
  rw [← readAt_map, h, Category.comp_id]

variable [HasEqualizers C]

local notation "E" => equalizer (readAt H r u) (𝟙 Y)
local notation "j" => equalizer.ι (readAt H r u) (𝟙 Y)

/-- The equalizer keeps exactly the coordinates that agree with the coordinates of
the section they induce. Its universal section is the original section restricted to it. -/
def actualUniversalReadoutEqualizer :
    H.RepresentableBy E where
  homEquiv {T} :=
    { toFun := fun f => H.map (f ≫ j).op u
      invFun := fun x => equalizer.lift (readAt H r x) (readAt_fixed H r u h x)
      left_inv := by
        intro f
        apply (cancel_mono j).mp
        rw [equalizer.lift_ι, readAt_map, Category.assoc, equalizer.condition, Category.comp_id]
      right_inv := by
        intro x
        change H.map (equalizer.lift (readAt H r x) (readAt_fixed H r u h x) ≫ j).op u = x
        rw [equalizer.lift_ι, h] }
  homEquiv_comp {T T'} f g := by
    change H.map ((f ≫ g) ≫ j).op u = H.map f.op (H.map (g ≫ j).op u)
    rw [Category.assoc, op_comp, CategoryTheory.Functor.map_comp_apply]

include h in
/-- Reading the section at a point of the equalizer gives the original projected point. -/
theorem actualUniversalReadoutEqualizer_read {T : C} (f : T ⟶ E) :
    readAt H r ((actualUniversalReadoutEqualizer H r u h).homEquiv f) = f ≫ j := by
  change readAt H r (H.map (f ≫ j).op u) = _
  rw [readAt_map, Category.assoc, equalizer.condition, Category.comp_id]

end WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} [J.Subcanonical]
    (U : D ⥤ C) [U.IsCoverDense J] [U.IsLocallyFull J]
    (H : Sheaf J (Type v)) {Y : C}
    (read : U.op ⋙ H.obj ⟶ U.op ⋙ yoneda.obj Y) (u : H.obj.obj (op Y))

/-- A natural coordinate map given on the dense tests extends to every scheme. -/
def actualDenseReadout : H.obj ⟶ yoneda.obj Y :=
  CategoryTheory.Functor.IsCoverDense.sheafHom (ℱ' := J.yoneda.obj Y) read

/-- The extended coordinate map agrees with the specified coordinates on each chosen test. -/
theorem actualDenseReadout_app (T : D) (x : H.obj.obj (op (U.obj T))) :
    (actualDenseReadout U H read).app (op (U.obj T)) x = read.app (op T) x := by
  have e := CategoryTheory.Functor.IsCoverDense.sheafHom_restrict_eq
    (ℱ' := J.yoneda.obj Y) read
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op T)) x

/-- Reconstruction on the dense tests implies the actual left inverse on all objects. -/
theorem actualDenseReadout_recover
    (h : ∀ (T : D) (x : H.obj.obj (op (U.obj T))), H.obj.map (read.app (op T) x).op u = x)
    (V : C) (x : H.obj.obj (op V)) :
    H.obj.map ((actualDenseReadout U H read).app (op V) x).op u = x := by
  apply CategoryTheory.Functor.IsCoverDense.ext U H V
  intro T f
  let r := actualDenseReadout U H read
  have he : f ≫ r.app (op V) x = read.app (op T) (H.obj.map f.op x) :=
    (readAt_map H.obj r f x).symm.trans (actualDenseReadout_app U H read T _)
  change H.obj.map f.op (H.obj.map (r.app (op V) x).op u) = _
  rw [← CategoryTheory.Functor.map_comp_apply, ← op_comp, he]
  exact h T _

end WP.AlgebraicGeometry
