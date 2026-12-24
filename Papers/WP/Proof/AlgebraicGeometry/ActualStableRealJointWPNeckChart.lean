import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianTransport

/-! Analytic necklaces with the true smoothing parameter as a coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)

open Filter Forget.Fibre StableMarkedFamilyOver
open scoped _root_.Topology
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n d : ℕ} {ι : Type} (Y : ι → StableMarkedFamilyOver k g n) (i : ι)
  [IsAffine (Y i).base] (A : LocalChart (Y i).ground d) {x : Model d}
local notation "F" => StableMarkedFamilyOver.family (Y i)
local notation "p" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y i)))


theorem modeled_chart [LocallyOfFiniteType (Y i).ground] (hx : x ∈ A.domain)
    (hc : ∀ L : StableMarkedCurveFamily D g n, AtlasAt Y Jet.base L) :
    let I := Nodes F (A.point x)
    ∃ (e : I ↪ Fin d) (c : OpenPartialHomeomorph (Model d) (Model d))
      (M : ∀ j : I, Sheet.ModelAt F (j.val ≫ SmoothingDensity.inc F)),
      x ∈ c.source ∧ c x = 0 ∧ AnalyticAt ℂ c x ∧ AnalyticAt ℂ c.symm 0 ∧
      ∀ᶠ z in 𝓝 (0 : Model d), z ∈ c.target ∧ c.symm z ∈ A.domain ∧
        (Smooth (pullback.snd p (A.point (c.symm z))) ↔ ∀ j, z (e j) ≠ 0) ∧
        ∀ j, (M j).pair.parameter (A.point (c.symm z)) = z (e j) := by
  obtain ⟨P,M,hP,hM⟩ := modeled_parameters Y i A hx hc
  let _ := finite_nodes F (A.point x)
  obtain ⟨e,f,ha,he,h₀,L,hL⟩ := P.coordinates
  have ht : HasStrictFDerivAt f L.toContinuousLinearMap x := by
    rw [← hL.fderiv]
    exact ha.hasStrictFDerivAt
  let c := ht.toOpenPartialHomeomorph f
  have h : x ∈ c.source := ht.mem_toOpenPartialHomeomorph_source
  have h₁ : c x = 0 := h₀
  have hi : AnalyticAt ℂ c.symm 0 := by
    rw [← h₁]
    exact c.analyticAt_symm' (i := L) h ha hL.fderiv
  have hk : Tendsto c.symm (𝓝 0) (𝓝 x) := by
    have h₂ : c.symm 0 = x := h₁ ▸ c.left_inv h
    exact hi.continuousAt.tendsto.trans (tendsto_id.mono_right (by rw [h₂]))
  refine ⟨e,c,M,h,h₁,ha,hi,?_⟩
  have ho : 0 ∈ c.target := h₁ ▸ c.map_source h
  filter_upwards [c.open_target.eventually_mem ho,hk.eventually (A.isOpen.eventually_mem hx),
    hk.eventually hP,hk.eventually hM] with z hz hA hz' hz''
  have hE (j) : P.f j (c.symm z) = z (e j) := by
    rw [← he]
    exact congrFun (c.right_inv hz) _
  refine ⟨hz,hA,hz'.trans (forall_congr' fun j => ?_),fun j => (hz'' j).trans (hE j)⟩
  rw [hE]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
