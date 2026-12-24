import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.Topology.Sheaves.Flasque

/-! Injective additive sheaves have surjective restrictions, via the
sheafification of the free additive representable of each open. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Functor Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

universe u
variable {X : TopCat.{u}}

private abbrev freeOpenPresheaf (U : Opens X) : TopCat.Presheaf AddCommGrpCat.{u} X :=
  yoneda.obj U ⋙ AddCommGrpCat.free

private abbrev freeOpenSheaf (U : Opens X) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (freeOpenPresheaf U)

private def freeOpenPresheafMap {U V : Opens X} (i : V ⟶ U) :
    freeOpenPresheaf V ⟶ freeOpenPresheaf U :=
  (whiskeringRight (Opens X)ᵒᵖ (Type u) AddCommGrpCat.{u}).obj AddCommGrpCat.free |>.map
    (yoneda.map i)

private theorem freeOpenPresheafMap_mono {U V : Opens X} (i : V ⟶ U) :
    Mono (freeOpenPresheafMap i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro W
  change Mono (AddCommGrpCat.free.map ((yoneda.map i).app W))
  have : Mono ((yoneda.map i).app W) :=
    (mono_iff_injective _).2 (fun a b _ => Subsingleton.elim (α := unop W ⟶ V) a b)
  infer_instance

private def sectionRepresentable (U : Opens X) (I : TopCat.Sheaf AddCommGrpCat.{u} X) :
    (freeOpenSheaf U ⟶ I) ≃ I.obj.obj (op U) :=
  ((sheafificationAdjunction _ _).homEquiv (freeOpenPresheaf U) I).trans
    (((AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ).homEquiv (yoneda.obj U) I.obj).trans
      yonedaEquiv)

private theorem sectionRepresentable_restriction {U V : Opens X} (i : V ⟶ U)
    (I : TopCat.Sheaf AddCommGrpCat.{u} X) (φ : freeOpenSheaf U ⟶ I) :
    sectionRepresentable V I
      ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
        (freeOpenPresheafMap i) ≫ φ) =
      I.obj.map i.op (sectionRepresentable U I φ) := by
  unfold sectionRepresentable
  simp only [Equiv.trans_apply, freeOpenPresheafMap, Adjunction.homEquiv_naturality_left]
  let adj := AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ
  let h := (sheafificationAdjunction _ _).homEquiv (freeOpenPresheaf U) I φ
  let free := (whiskeringRight (Opens X)ᵒᵖ (Type u) AddCommGrpCat.{u}).obj AddCommGrpCat.free
  change yonedaEquiv (adj.homEquiv _ _ (free.map (yoneda.map i) ≫ h)) = _
  dsimp only [free]
  rw [Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality (adj.homEquiv _ _ h) i).symm

/-- Injectivity in the actual category of additive sheaves implies flasqueness. -/
theorem additive_sheaf_isFlasque_of_injective
    (I : TopCat.Sheaf AddCommGrpCat.{u} X) [Injective I] :
    TopCat.Sheaf.IsFlasque I := by
  constructor
  intro U V i
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro s
  let m := freeOpenPresheafMap i.unop
  have : Mono m := freeOpenPresheafMap_mono i.unop
  let e := (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map m
  have : Mono e := inferInstance
  let φ := (sectionRepresentable (unop V) I).symm s
  let ψ := Injective.factorThru φ e
  refine ⟨sectionRepresentable (unop U) I ψ, ?_⟩
  have h := sectionRepresentable_restriction i.unop I ψ
  rw [show (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
    (freeOpenPresheafMap i.unop) = e from rfl, Injective.comp_factorThru] at h
  exact h.symm.trans ((sectionRepresentable (unop V) I).apply_symm_apply s)

end WP.AlgebraicGeometry.AffineH1
