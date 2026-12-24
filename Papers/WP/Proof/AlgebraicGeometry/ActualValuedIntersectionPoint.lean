import Papers.WP.Proof.AlgebraicGeometry.ActualValuedCutLabels

/-! Separating a stable rational tree along its attaching points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


open WP.Geometry.ComponentStability WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.NonzeroProjectiveLine RationalTree SimpleGraph TopologicalSpace
open Scheme.IdealSheafData

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
/-- A rational section of a finite reduced scheme over a field is an open immersion. -/
theorem finite_section_open [Finite ↥X] [IsReduced X] (q : X ⟶ k) [LocallyOfFiniteType q]
    [IsSeparated q] (s : k ⟶ X) (hs : s ≫ q = 𝟙 _) : IsOpenImmersion s := by
  let : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace q
  let : DiscreteTopology ↥X := inferInstance
  let U : X.Opens := ⟨Set.range s,isOpen_discrete _⟩
  let a := IsOpenImmersion.lift U.ι s (show Set.range s ⊆ Set.range U.ι by
    rw [Scheme.Opens.range_ι]; exact Set.Subset.rfl)
  have ha : a ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
  have : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id q _ hs
  have : IsClosedImmersion a := by
    have : IsClosedImmersion (a ≫ U.ι) := ha.symm ▸ inferInstanceAs (IsClosedImmersion s)
    exact IsClosedImmersion.of_comp a U.ι
  have : Surjective a := by
    constructor
    intro y
    obtain ⟨z,hz⟩ := y.property
    exact ⟨z,Subtype.ext ((congrArg (fun f => f z) ha).trans hz)⟩
  have : IsIso a := isIso_of_isClosedImmersion_of_surjective a
  rw [← ha]
  infer_instance

/-- A nonempty single-point subscheme of the finite reduced intersection
of the original components is precisely the original base field. -/
theorem subsingleton_iso [Finite ↥X] [IsReduced X] (q : X ⟶ k)
    [LocallyOfFiniteType q] [IsSeparated q]
    [Subsingleton ↥Y] [Nonempty ↥Y] (i : Y ⟶ X) [IsClosedImmersion i] :
    IsIso (i ≫ q) := by
  let t := i ≫ q
  let y := Classical.choice (inferInstance : Nonempty ↥Y)
  let u := finiteReducedScheme_rationalPoint t y
  have hu : u ≫ t = 𝟙 _ := finiteReducedScheme_rationalPoint_ground _ _
  have : IsOpenImmersion (u ≫ i) := finite_section_open q _ ((Category.assoc _ _ _).trans hu)
  have hr : Set.range i ⊆ Set.range (u ≫ i) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨groundPoint K,congrArg i (Subsingleton.elim _ z)⟩
  let g := IsOpenImmersion.lift (u ≫ i) i hr
  have hg : g ≫ u ≫ i = i := IsOpenImmersion.lift_fac _ _ _
  have hgu : g ≫ u = 𝟙 _ := (cancel_mono i).mp (by rw [Category.assoc,hg,Category.id_comp])
  have hgt : g = t := by
    rw [← Category.comp_id g, ← hu, ← Category.assoc, hgu, Category.id_comp]
  exact ⟨u,show t ≫ u = 𝟙 _ by rw [← hgt,hgu],hu⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
