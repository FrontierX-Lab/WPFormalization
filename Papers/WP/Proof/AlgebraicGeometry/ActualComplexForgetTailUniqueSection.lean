import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeDisjoint
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteDiagonal

/-! A closed condition selecting one point of a proper unramified scheme cuts out a section. -/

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

namespace Tail

open Scheme.IdealSheafData

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {A B C D S T U V W X : Scheme.{0}}

theorem geometric_mono (p : T ⟶ S) [FormallyUnramified p] [LocallyOfFiniteType p]
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (u v : pt K ⟶ T), u ≫ p = v ≫ p → u = v) :
    Mono p := by
  let d := pullback.diagonal p
  let _ : IsOpenImmersion d := FormallyUnramified.isOpenImmersion_diagonal p
  apply (pullback.isIso_diagonal_iff p).mp
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top d
  apply TopologicalSpace.Opens.ext
  apply Set.range_eq_univ.mpr
  intro x
  obtain ⟨K,_,_,w,hw⟩ := lift_point _ x
  let a := w ≫ pullback.fst p p
  let b := w ≫ pullback.snd p p
  have hab := h K a b (by unfold a b; rw [Category.assoc,Category.assoc,pullback.condition])
  have e : a ≫ d = w := by
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.diagonal_fst]
      exact Category.comp_id _
    rw [Category.assoc,pullback.diagonal_snd,Category.comp_id]
    exact hab
  exact ⟨a (IsLocalRing.closedPoint K),
    (congrArg (fun f : pt K ⟶ pullback p p => f (IsLocalRing.closedPoint K)) e).trans hw⟩

theorem section_of_points (p : T ⟶ S) [IsReduced S] [IsProper p] [FormallyUnramified p]
    (Z : Set T) (hZ : IsClosed Z)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : pt K ⟶ S),
      ∃! y : pt K ⟶ T, y ≫ p = x ∧ Set.range y ⊆ Z) :
    ∃ y : S ⟶ T, y ≫ p = 𝟙 _ ∧ Set.range y ⊆ Z := by
  let B : TopologicalSpace.Closeds T := ⟨Z,hZ⟩
  let j := (vanishingIdeal B).subschemeι
  have hj : Set.range j = Z := by unfold j; rw [range_subschemeι]; rfl
  have hs : Surjective (j ≫ p) := by
    constructor
    intro b
    obtain ⟨K,_,_,x,hx⟩ := lift_point _ b
    obtain ⟨y,⟨hy,hz⟩,_⟩ := h K x
    rw [← hj] at hz
    obtain ⟨w,hw⟩ := hz (Set.mem_range_self (IsLocalRing.closedPoint K))
    exact ⟨w,(congrArg p hw).trans
      ((congrArg (fun f : pt K ⟶ S => f (IsLocalRing.closedPoint K)) hy).trans hx)⟩
  let _ : FormallyUnramified j := inferInstance
  let _ : FormallyUnramified (j ≫ p) := MorphismProperty.comp_mem _ j p inferInstance inferInstance
  have hm : Mono (j ≫ p) := by
    apply geometric_mono
    intro K _ _ u v e
    apply (cancel_mono j).mp
    apply (h K (u ≫ j ≫ p)).unique
    · exact ⟨Category.assoc _ _ _,fun t ⟨z,hz⟩ => hj ▸ (show t ∈ Set.range j from ⟨u z,hz⟩)⟩
    exact ⟨(Category.assoc _ _ _).trans e.symm,fun t ⟨z,hz⟩ =>
      hj ▸ (show t ∈ Set.range j from ⟨v z,hz⟩)⟩
  have hc : IsClosedImmersion (j ≫ p) :=
    (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨inferInstance,hm⟩
  let _ := isIso_of_isClosedImmersion_of_surjective (j ≫ p)
  refine ⟨inv (j ≫ p) ≫ j,by rw [Category.assoc,IsIso.inv_hom_id],?_⟩
  rw [← hj]
  exact fun _ ⟨z,hz⟩ => ⟨inv (j ≫ p) z,hz⟩

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
