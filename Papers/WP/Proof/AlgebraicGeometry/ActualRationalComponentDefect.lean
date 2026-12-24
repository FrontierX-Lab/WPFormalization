import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionComponentCount
import Papers.WP.Proof.Geometry.ActualGlobalSectionConormal
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Noetherian

/-! The original closed rational components give a genuine disjoint
coproduct and a short exact structure-module comparison on the fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {n : ℕ}
  {q : X ⟶ Spec (CommRingCat.of K)}
  {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)}
  (hStable : RationalComponentStable q s)

/-- The actual closed embedding of each original rational component. -/
def actualRationalComponentMap (Z : IrreducibleComponent X) : projectiveLine K ⟶ X :=
  (hStable Z.val Z.property).choose

theorem actualRationalComponentMap_closed (Z : IrreducibleComponent X) :
    IsClosedImmersion (actualRationalComponentMap hStable Z) :=
  (hStable Z.val Z.property).choose_spec.1

theorem actualRationalComponentMap_ground (Z : IrreducibleComponent X) :
    actualRationalComponentMap hStable Z ≫ q = lineStructureMorphism K :=
  (hStable Z.val Z.property).choose_spec.2.1

theorem actualRationalComponentMap_range (Z : IrreducibleComponent X) :
    Set.range (actualRationalComponentMap hStable Z) = Z.val :=
  (hStable Z.val Z.property).choose_spec.2.2.1

abbrev rationalComponentCoproduct (X : Scheme.{0}) (K : Type) [Field K] : Scheme.{0} :=
  ∐ fun _ : IrreducibleComponent X => projectiveLine K

/-- The disjoint coproduct maps by the actual original inclusions. -/
def actualRationalComponentCoproductMap : rationalComponentCoproduct X K ⟶ X :=
  Sigma.desc (actualRationalComponentMap hStable)

@[reassoc] theorem actualRationalComponentCoproductMap_inclusion (Z : IrreducibleComponent X) :
    Sigma.ι (fun _ : IrreducibleComponent X => projectiveLine K) Z ≫
      actualRationalComponentCoproductMap hStable =
      actualRationalComponentMap hStable Z :=
  Sigma.ι_comp_desc _ _

theorem actualRationalComponentCoproductMap_surjective :
    Surjective (actualRationalComponentCoproductMap hStable) := by
  constructor
  intro x
  have hx : x ∈ ⋃₀ irreducibleComponents ↥X := by
    rw [sUnion_irreducibleComponents]
    exact Set.mem_univ _
  obtain ⟨Z,hZ,hxZ⟩ := hx
  let A : IrreducibleComponent X := ⟨Z,hZ⟩
  obtain ⟨z,hz⟩ : x ∈ Set.range (actualRationalComponentMap hStable A) := by
    rw [actualRationalComponentMap_range]
    exact hxZ
  refine ⟨Sigma.ι (fun _ : IrreducibleComponent X => projectiveLine K) A z, ?_⟩
  exact (congrArg (fun f : projectiveLine K ⟶ X => f z)
    (actualRationalComponentCoproductMap_inclusion hStable A)).trans hz

abbrev actualRationalComponentPushforward : X.Modules :=
  (Scheme.Modules.pushforward (actualRationalComponentCoproductMap hStable)).obj
    (unit (rationalComponentCoproduct X K))

/-- The actual structure-unit map into the pushforward from the
entire disjoint coproduct. -/
def actualRationalComponentUnit :
    unit X ⟶ actualRationalComponentPushforward hStable :=
  SheafOfModules.unitToPushforwardObjUnit
    (actualRationalComponentCoproductMap hStable).toRingCatSheafHom

private theorem noetherianSpace_of_finite_openCover {Y : Scheme.{0}}
    (U : Y.OpenCover) [Finite U.I₀] (h : ∀ i, NoetherianSpace ↥(U.X i)) :
    NoetherianSpace ↥Y := by
  let : ∀ i, NoetherianSpace (Set.range (U.f i)) := fun i =>
    @NoetherianSpace.range _ _ _ _ (h i) (U.f i) (U.f i).continuous
  apply noetherian_univ_iff.mp
  rw [← U.iUnion_range]
  exact NoetherianSpace.iUnion _

theorem rationalComponentCoproduct_noetherianSpace [Finite (IrreducibleComponent X)] :
    NoetherianSpace ↥(rationalComponentCoproduct X K) := by
  let U := sigmaOpenCover (fun _ : IrreducibleComponent X => projectiveLine K)
  let : Finite U.I₀ := inferInstanceAs (Finite (IrreducibleComponent X))
  apply noetherianSpace_of_finite_openCover U
  intro _
  let V := lineTwoChartCover K
  let : Finite V.I₀ := inferInstanceAs (Finite Bool)
  apply noetherianSpace_of_finite_openCover V
  intro b
  change NoetherianSpace ↥(Spec (CommRingCat.of (Polynomial K)))
  infer_instance

theorem actualRationalComponentUnit_mono [IsReduced X] [Finite (IrreducibleComponent X)] :
    Mono (actualRationalComponentUnit hStable) := by
  let f := actualRationalComponentCoproductMap hStable
  let : NoetherianSpace ↥(rationalComponentCoproduct X K) :=
    rationalComponentCoproduct_noetherianSpace (K := K) (X := X)
  let : Surjective f := actualRationalComponentCoproductMap_surjective hStable
  let : IsSchemeTheoreticallyDominant f := IsSchemeTheoreticallyDominant.of_isDominant f
  apply Functor.mono_of_mono_map (SheafOfModules.forget X.ringCatSheaf)
  change Mono (actualRationalComponentUnit hStable).val
  apply PresheafOfModules.mono_of_injective
  intro U a b hab
  exact f.app_injective U.unop hab

/-- The actual sheaf quotient recording the failure of componentwise
sections to descend to the original reduced curve. -/
abbrev actualRationalComponentDefect : X.Modules :=
  cokernel (actualRationalComponentUnit hStable)

def actualRationalComponentComplex : ShortComplex X.Modules :=
  ShortComplex.mk (actualRationalComponentUnit hStable)
    (cokernel.π (actualRationalComponentUnit hStable)) (by simp)

theorem actual_rationalComponentComplex_shortExact [IsReduced X]
    [Finite (IrreducibleComponent X)] :
    (actualRationalComponentComplex hStable).ShortExact := by
  let : Mono (actualRationalComponentUnit hStable) := actualRationalComponentUnit_mono hStable
  exact {
    exact := ShortComplex.exact_cokernel _
    mono_f := inferInstanceAs (Mono (actualRationalComponentUnit hStable))
    epi_g := coequalizer.π_epi }

end WP.AlgebraicGeometry.MarkedCurves
