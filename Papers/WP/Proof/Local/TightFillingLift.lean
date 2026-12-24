import Papers.WP.Proof.Local.TightFillingKernel
import Papers.WP.Proof.Tight.ProtectedCappedClasses

/-! Exactness and surjectivity of the deck homomorphism of a cusp filling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut.TightFill
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.BorderedSource
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "π₀" => OrbitSurface.projection Γ
open WP.V5.Stage1.CorePI1 FundamentalGroup
open Axial.CyclicCoordinates

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π₁" => OrbitSurface.projection Δ
variable (J₀ : FilledPoint Γ ≃ₜ OrbitSurface Δ)
  (F : C(ℍ, ℍ)) (e : Γ →* Δ)
variable (hf : ∀ z, OrbitSurface.projection Δ (F z) =
    J₀ (oldPoint Γ (OrbitSurface.projection Γ z))) (he : ∀ a z, F (a • z) = e a • F z)

abbrev target : C(FilledPoint Γ, OrbitSurface Δ) := ⟨J₀, J₀.continuous⟩
abbrev embedOld : C(OrbitSurface Γ, OrbitSurface Δ) :=
  (target Γ Δ J₀).comp (oldInclusion Γ)

local notation "E" => embedOld Γ Δ J₀

include J₀ he hf in
theorem loop (z : ℍ) (d : Γ) :
    mapOfEq (E) (hf z).symm ((Loops.fundamentalGroupEquiv Γ z).symm (MulOpposite.op d)) =
      (Loops.fundamentalGroupEquiv Δ (F z)).symm (MulOpposite.op (e d)) := by
  let _ : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  let a := PathConnectedSpace.somePath z (d • z)
  let b : Path (F z) (e d • F z) := (a.map F.continuous).cast rfl (he d z).symm
  have ha : (Loops.fundamentalGroupEquiv Γ z).symm (MulOpposite.op d) =
      Loops.projectedLoopClass Γ d a := by
    apply (Loops.fundamentalGroupEquiv Γ z).injective
    rw [MulEquiv.apply_symm_apply, Loops.fundamentalGroupEquiv_projectedLoop]
  have hb : (Loops.fundamentalGroupEquiv Δ (F z)).symm (MulOpposite.op (e d)) =
      Loops.projectedLoopClass Δ (e d) b := by
    apply (Loops.fundamentalGroupEquiv Δ (F z)).injective
    rw [MulEquiv.apply_symm_apply, Loops.fundamentalGroupEquiv_projectedLoop]
  rw [ha, hb, mapOfEq_apply]
  apply congrArg Path.Homotopic.Quotient.mk
  exact Path.ext (funext fun t => (hf (a t)).symm)

include J₀ he hf in
theorem onto : Function.Surjective e := by
  let z := UpperHalfPlane.I
  have hs : Function.Surjective (mapOfEq (E) (hf z).symm) := by
    rw [pi1_mapOfEq_surjective_iff, embedOld, pi1_map_comp]
    exact (pi1_map_homeomorph_bijective J₀ _).2.comp (oldPoint_fundamentalGroup_surjective Γ _)
  intro d
  obtain ⟨a,ha⟩ := hs ((Loops.fundamentalGroupEquiv Δ (F z)).symm (MulOpposite.op d))
  let b := ((Loops.fundamentalGroupEquiv Γ z) a).unop
  refine ⟨b, MulOpposite.op_injective ((Loops.fundamentalGroupEquiv Δ (F z)).symm.injective ?_)⟩
  rw [← loop Γ Δ J₀ F e hf he z b]
  simpa only [b, MulOpposite.op_unop, MulEquiv.symm_apply_apply] using ha

theorem map_of_eq_one {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (a : FundamentalGroup X x) :
    mapOfEq f h a = 1 ↔ map f x a = 1 := by
  subst y
  rw [mapOfEq_apply]
  induction a using Path.Homotopic.Quotient.ind with
  | _ a => rfl

include J₀ he hf in
theorem quotient [Finite (ParabolicCuspClass Γ)] {G : Type*} [Group G] (φ : Γ →* G)
    (hφ : ∀ b : primitiveParabolics Γ, φ b.val = 1) (d : Γ) (hd : e d = 1) :
    φ d = 1 := by
  let z := UpperHalfPlane.I
  apply kernel Γ z φ hφ d
  apply (pi1_map_homeomorph_bijective J₀ _).1
  rw [map_one]
  have h := loop Γ Δ J₀ F e hf he z d
  rw [hd, MulOpposite.op_one, map_one, map_of_eq_one, embedOld, pi1_map_comp] at h
  exact h

include J₀ he hf in
omit [DiscreteTopology Δ] in
theorem fibre (z w : ℍ) (h : F z = F w) :
    ∃ a : Γ, e a = 1 ∧ a • z = w := by
  have hx : π₀ z = π₀ w := by
    apply (oldPoint_isOpenEmbedding Γ).injective
    apply J₀.injective
    rw [← hf, ← hf, h]
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hx
  refine ⟨a, ?_, ha⟩
  apply IsCancelSMul.right_cancel _ _ (F z)
  rw [← he, ha, one_smul, h]

end WP.V5.GenuineChildCut.TightFill
