import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreTraitComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchMarkValuationOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSmoothManyMarksDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFreshParameterDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointFieldIntegral

/-! The moving section of a smooth marked curve at its own valuation stalk. -/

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

namespace Moving

open TopologicalSpace

variable (F : StableMarkedCurveFamily k g n) (t : Fin n)

abbrev mark := F.prestable.marks t
abbrev z := mark F t (IsLocalRing.closedPoint ℂ)
abbrev R := F.prestable.curve.presheaf.stalk (z F t)
abbrev V := Spec (R F t)
abbrev m : V F t ⟶ F.prestable.curve := F.prestable.curve.fromSpecStalk (z F t)
abbrev x : k ⟶ V F t := Spec.map (Scheme.stalkClosedPointTo (mark F t))
abbrev q : V F t ⟶ k := m F t ≫ F.prestable.projection
abbrev E := cartesianStableFamily F (q F t)

def a : V F t ⟶ (E F t).prestable.curve :=
  pullback.lift (m F t) (𝟙 _) (Category.id_comp _).symm

theorem xm : x F t ≫ m F t = mark F t :=
  Scheme.Spec_stalkClosedPointTo_fromSpecStalk (mark F t)

theorem base : x F t ≫ q F t = 𝟙 _ := by
  rw [q,← Category.assoc,xm]
  exact F.prestable.section_eq t

theorem section_eq : a F t ≫ (E F t).prestable.projection = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem coincide : x F t ≫ a F t = x F t ≫ (E F t).prestable.marks t := by
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,
      show a F t ≫ _ = _ from pullback.lift_fst _ _ _,
      show (E F t).prestable.marks t ≫ _ = _ from cartesianMarks_fst _ _ _ F.prestable.section_eq t,
      ← Category.assoc,base,Category.id_comp]
    exact xm F t
  rw [Category.assoc,Category.assoc]
  exact congrArg (x F t ≫ ·) ((section_eq F t).trans ((E F t).prestable.section_eq t).symm)

theorem collision : a F t (IsLocalRing.closedPoint (R F t)) =
    (E F t).prestable.marks t (IsLocalRing.closedPoint (R F t)) := by
  have h := congrArg (fun f : k ⟶ (E F t).prestable.curve => f (IsLocalRing.closedPoint ℂ))
    (coincide F t)
  have hx : x F t (IsLocalRing.closedPoint ℂ) = IsLocalRing.closedPoint (R F t) :=
    Spec_closedPoint (f := Scheme.stalkClosedPointTo (mark F t))
  simpa only [Scheme.Hom.comp_apply,hx] using h

variable [Smooth F.prestable.projection]

theorem integral : IsIntegral F.prestable.curve := by
  let p := F.prestable.projection
  let _ : Smooth (𝟙 _ ≫ p) := by rw [Category.id_comp]; infer_instance
  have hd := RationalGluing.smooth_open_dimension F (𝟙 _)
  rw [Category.id_comp] at hd
  let _ := actualMarkedIrreducibleFibres_of_smooth (𝟙 k) F ℂ (𝟙 _)
  let u := pullback.fst p (𝟙 k)
  let _ : IrreducibleSpace F.prestable.curve := u.surjective.irreducibleSpace u.continuous
  let _ := chart_reduced F
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem valuation : letI := integral F; ValuationRing (R F t) := by
  let _ := integral F
  let _ := noetherian F
  let _ := stableMarked_section_isClosedImmersion F t
  have h : Set.range (mark F t) = {z F t} := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact congrArg (mark F t) (Subsingleton.elim _ _)
    rintro rfl
    exact Set.mem_range_self _
  have hz : IsClosed ({z F t} : Set F.prestable.curve) :=
    h ▸ (mark F t).isClosedEmbedding.isClosed_range
  have hp := actualSmoothAt_closedPoint_maximalIdeal_isPrincipal F.prestable.projection _ hz
    (actualStableMark_smoothAt_overField F t _)
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R F t)).out 5 2).mp hp

theorem distinct : a F t ≠ (E F t).prestable.marks t := by
  let _ := integral F
  let _ := stableMarked_section_isClosedImmersion F t
  intro he
  have hm : m F t = q F t ≫ mark F t := by
    calc
      _ = a F t ≫ pullback.fst F.prestable.projection (q F t) := (pullback.lift_fst _ _ _).symm
      _ = _ := he.symm ▸ cartesianMarks_fst _ _ _ F.prestable.section_eq t
  have hg : genericPoint F.prestable.curve ∈ Set.range (m F t) := by
    rw [m,Scheme.range_fromSpecStalk]
    exact genericPoint_specializes _
  obtain ⟨y,hy⟩ := (stable_mark_dense F t).nonempty
  apply (genericPoint_specializes y).mem_open
    (mark F t).isClosedEmbedding.isClosed_range.isOpen_compl hy
  obtain ⟨w,hw⟩ := hg
  exact ⟨q F t w,(congrArg (fun f : V F t ⟶ F.prestable.curve => f w) hm.symm).trans hw⟩

end Moving

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
