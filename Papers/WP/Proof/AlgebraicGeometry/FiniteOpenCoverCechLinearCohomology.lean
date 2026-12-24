import Mathlib.LinearAlgebra.Quotient.Defs
import Papers.WP.Proof.AlgebraicGeometry.FiniteOpenCoverCechCohomology
import Papers.WP.Proof.AlgebraicGeometry.TildeAdditiveSheafSections

/-! Finite Čech cohomology on the actual opens of a scheme with the original
section scalars and the differential on full triple intersections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

universe u
variable {X : Scheme.{u}} {n : ℕ} {F G : AdditiveSheaves X}
variable (U : Fin n → X.Opens) (f : F ⟶ G)

/-- The component morphisms of the sheaf map send actual local cocycles to
actual local cocycles. -/
def openCoverOneCocyclesMap : openCoverOneCocycles F U →+ openCoverOneCocycles G U where
  toFun c := ⟨fun j k => f.hom.app (op (U j ⊓ U k)) (c.val j k), by
    intro j k l W hj hk hl
    have h := congrArg (f.hom.app (op W)) (c.property j k l W hj hk hl)
    simpa only [map_add, ← app_abRes] using h⟩
  map_zero' := by
    apply Subtype.ext
    funext j k
    simp
  map_add' c d := by
    apply Subtype.ext
    funext j k
    change f.hom.app (op (U j ⊓ U k)) (c.val j k + d.val j k) = _
    rw [map_add]
    rfl

theorem openCoverOneCocyclesMap_differential (a : ∀ j, F.obj.obj (op (U j))) :
    openCoverOneCocyclesMap U f (openCoverZeroDifferential F U a) =
      openCoverZeroDifferential G U (fun j => f.hom.app (op (U j)) (a j)) := by
  apply Subtype.ext
  funext j k
  change f.hom.app (op (U j ⊓ U k)) (abRes F inf_le_left (a j) - abRes F inf_le_right (a k)) =
    abRes G inf_le_left (f.hom.app (op (U j)) (a j)) -
      abRes G inf_le_right (f.hom.app (op (U k)) (a k))
  simp only [map_sub, app_abRes]

/-- Induced map in degree one on the actual cohomology of the specified cover. -/
def openCoverCechH1Map : OpenCoverCechH1 F U →+ OpenCoverCechH1 G U :=
  QuotientAddGroup.lift (openCoverZeroDifferential F U).range
    ((QuotientAddGroup.mk' (openCoverZeroDifferential G U).range).comp
      (openCoverOneCocyclesMap U f)) (by
      rintro _ ⟨a,rfl⟩
      change QuotientAddGroup.mk' _ (openCoverOneCocyclesMap U f
        (openCoverZeroDifferential F U a)) = 0
      rw [openCoverOneCocyclesMap_differential]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩)

end WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.AffineH1

universe u
variable {X : Scheme.{u}} {K : Type u} [CommRing K] {n : ℕ}
variable (F : TopCat.Sheaf (ModuleCat.{u} K) X) (U : Fin n → X.Opens)

private abbrev moduleAb : AdditiveSheaves X :=
  (forgetCoefficients (J := Opens.grothendieckTopology X)).obj F

private abbrev moduleRes {V W : X.Opens} (h : W ≤ V) :
    F.obj.obj (op V) →ₗ[K] F.obj.obj (op W) :=
  (F.obj.map (homOfLE h).op).hom

/-- Actual degree-one cocycles retain the scalar action on their local sections. -/
def openCoverOneCocycleSubmodule :
    Submodule K (∀ j k, F.obj.obj (op (U j ⊓ U k))) where
  __ := (openCoverOneCocycles (moduleAb F) U).toAddSubmonoid
  smul_mem' := by
    intro a c hc j k l W hj hk hl
    change moduleRes F (le_inf hj hk) (a • c j k) +
      moduleRes F (le_inf hk hl) (a • c k l) = moduleRes F (le_inf hj hl) (a • c j l)
    rw [map_smul, map_smul, map_smul, ← smul_add]
    exact congrArg (fun y : F.obj.obj (op W) => a • y) (hc j k l W hj hk hl)

/-- The original degree-zero coboundary is linear over the coefficient ring. -/
def openCoverZeroLinearDifferential :
    (∀ j, F.obj.obj (op (U j))) →ₗ[K] openCoverOneCocycleSubmodule F U where
  toFun := openCoverZeroDifferential (moduleAb F) U
  map_add' x y := (openCoverZeroDifferential (moduleAb F) U).map_add x y
  map_smul' a x := by
    apply Subtype.ext
    funext j k
    change moduleRes F inf_le_left (a • x j) - moduleRes F inf_le_right (a • x k) =
      a • (moduleRes F inf_le_left (x j) - moduleRes F inf_le_right (x k))
    rw [map_smul, map_smul, smul_sub]

/-- Linear Čech cohomology in degree one on an actual finite open cover. -/
abbrev OpenCoverLinearCechH1 :=
  (openCoverOneCocycleSubmodule F U) ⧸ (LinearMap.range (openCoverZeroLinearDifferential F U))

/-- Forgetting coefficients identifies the linear and additive Čech quotients. -/
def openCoverLinearCechH1AddEquiv : OpenCoverLinearCechH1 F U ≃+ OpenCoverCechH1 (moduleAb F) U :=
  QuotientAddGroup.quotientAddEquivOfEq
    (LinearMap.range_toAddSubgroup (openCoverZeroLinearDifferential F U))

theorem openCoverLinearCechH1AddEquiv_smul (a : K) (c : OpenCoverLinearCechH1 F U) :
    openCoverLinearCechH1AddEquiv F U (a • c) =
      openCoverCechH1Map U (coefficientAction F a) (openCoverLinearCechH1AddEquiv F U c) := by
  induction c using Submodule.Quotient.induction_on with
  | _ c => rfl

end WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.AffineH1

universe u
variable {X : Scheme.{u}} {K : Type u} [CommRing K] {n : ℕ}
variable (F : TopCat.Sheaf (ModuleCat.{u} K) X) (U : Fin n → X.Opens)

abbrev CechTripleOpen (j k l : Fin n) : X.Opens := U j ⊓ U k ⊓ U l

private lemma triple_le_jk (j k l : Fin n) : CechTripleOpen U j k l ≤ U j ⊓ U k := inf_le_left

private lemma triple_le_kl (j k l : Fin n) : CechTripleOpen U j k l ≤ U k ⊓ U l :=
  le_inf (inf_le_left.trans inf_le_right) inf_le_right

private lemma triple_le_jl (j k l : Fin n) : CechTripleOpen U j k l ≤ U j ⊓ U l :=
  le_inf (inf_le_left.trans inf_le_left) inf_le_right

/-- The differential from actual double intersections to actual triple intersections. -/
def openCoverOneLinearDifferential :
    (∀ j k, F.obj.obj (op (U j ⊓ U k))) →ₗ[K]
      (∀ j k l, F.obj.obj (op (CechTripleOpen U j k l))) where
  toFun c j k l := moduleRes F (triple_le_jk U j k l) (c j k) +
    moduleRes F (triple_le_kl U j k l) (c k l) - moduleRes F (triple_le_jl U j k l) (c j l)
  map_add' c d := by
    funext j k l
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' a c := by
    funext j k l
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_add, smul_sub]

/-- Testing on the full triple intersection suffices because each contained
open sees the actual restriction of the same equation. -/
theorem openCoverOneCocycleSubmodule_eq_ker :
    openCoverOneCocycleSubmodule F U = LinearMap.ker (openCoverOneLinearDifferential F U) := by
  ext c
  let G : AdditiveSheaves X := (forgetCoefficients (J := Opens.grothendieckTopology X)).obj F
  change IsOpenCoverOneCocycle G U c ↔ openCoverOneLinearDifferential F U c = 0
  constructor
  · intro h
    funext j k l
    exact sub_eq_zero.mpr (h j k l (CechTripleOpen U j k l) (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) inf_le_right)
  · intro h j k l W hj hk hl
    have h₀ : abRes G (triple_le_jk U j k l) (c j k) +
        abRes G (triple_le_kl U j k l) (c k l) = abRes G (triple_le_jl U j k l) (c j l) :=
      sub_eq_zero.mp (congrFun (congrFun (congrFun h j) k) l)
    have hw : W ≤ CechTripleOpen U j k l := le_inf (le_inf hj hk) hl
    simpa only [map_add, abRes_abRes] using congrArg (abRes G hw) h₀

end WP.AlgebraicGeometry.AffineH1
