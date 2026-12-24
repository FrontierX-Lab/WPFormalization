import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckForget
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutMeridian
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreUnchanged

/-! Recover the fixed old curve analytically from each noncolliding lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

theorem old_smooth (B : Lift hr C) (h : ∀ t, B.point ≠ C.prestable.marks t) :
    Smooth B.source.prestable.projection := by
  let _ := B.unchanged h
  rw [← B.over_base]
  infer_instance

theorem old_equiv (B : Lift hr C) [Smooth B.source.prestable.projection] :
    ∃ T : Surface h₁ B.source ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface hr C,
      (∀ x, T x = forgetPoint hr B x) ∧
      (∀ t : Fin n, T (Surface.marked h₁ t.succ) = Surface.marked hr t) ∧
      (T (Surface.marked h₁ 0)).point = B.point := by
  let _ := smooth_contract_iso hr B
  have hi : Injective (forgetPoint hr B) := by
    intro x y h
    exact Surface.ext ((cancel_mono B.contract).mp (congrArg Surface.point h))
  have hs : Surjective (forgetPoint hr B) := by
    intro y
    have he : y.point ≫ inv B.contract ≫ B.source.prestable.projection = 𝟙 _ := by
      rw [←B.over_base,IsIso.inv_hom_id_assoc,y.ground]
    exact ⟨⟨y.point ≫ inv B.contract,by rwa [Category.assoc]⟩,Surface.ext
      (show (y.point ≫ inv B.contract) ≫ B.contract = _ by simp)⟩
  let e := Equiv.ofBijective (forgetPoint hr B) ⟨hi,hs⟩
  let E := Continuous.homeoOfEquivCompactToT2 (f := e) (forget_holomorphic hr B).continuous
  obtain ⟨ha,hb⟩ := Developing.removable_equivalence E ∅ finite_empty
    (fun x _ => forget_holomorphic hr B x)
  exact ⟨⟨E.toEquiv,ha,hb⟩,fun _ => rfl,fun t => Surface.ext (B.marks t),rfl⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
