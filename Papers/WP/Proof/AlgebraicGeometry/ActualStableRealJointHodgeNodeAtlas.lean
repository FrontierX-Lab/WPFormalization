import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeNative

/-! The injection on a smoothing chart exists at every singular point of the original atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet PencilSlice StableMarkedFamilyOver Forget.Fibre StableReal
local notation "k" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

attribute [local instance] ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale


variable {g n : ℕ} (h : 2 < 2 * g + n) (i : Charts h)
local notation "F" => StableMarkedFamilyOver.family (families h i)
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable (F))


set_option maxHeartbeats 1300000 in
-- Compare the original pullback family with the lifted standard node chart.
theorem node_atlas (s : k ⟶ (families h i).base) (hs : s ≫ (families h i).ground = 𝟙 _)
    (z : k ⟶ pullback (p) s) (hz : z ≫ pullback.snd (p) s = 𝟙 _)
    (hn : ¬ SmoothAt (pullback.snd (p) s) (z o)) :
    ∃ (Z : Scheme.{0}) (j : Z ⟶ (F).prestable.curve)
      (C : ActualRelativeStandardNodeChart (p) j) (m : k ⟶ Z) (r : C.coeff),
      Etale j ∧ m ≫ j = z ≫ pullback.fst (p) s ∧ pull (special C m) r ≠ 0 ∧
        let S := Localization.Away r
        let a := algebraMap C.coeff S C.smoothing
        letI := actualUniversalNodeNativeAdjunctionModule S a
        a ∈ nonZeroDivisors S ∧ Function.Injective (actualNodeFundamentalDifferential S a) := by
  let _ := (F).prestable.proper
  let _ := (F).prestable.flat
  let _ := (F).prestable.lfp
  let y := z ≫ pullback.fst (p) s
  obtain ⟨Z,j,w,hw,hj,hc⟩ :=
    actualRelativeStandardNodeChart_cover_openRelativeOne_arbitraryBase (p)
      (fun K _ b => ((F).prestable.geometricFibres K b).nodal) (y o)
  obtain ⟨m,hm,_⟩ := actualEtale_lift_algebraicallyClosedPoint j y w hw
  rcases hc with ⟨_,hd⟩ | hC
  · have cov : ∀ L : StableMarkedCurveFamily D g n, AtlasAt (families h) Jet.base L :=
      StableReal.covers h Jet.base
    obtain ⟨t,ht,_,hno,_⟩ :=
      SmoothingDensity.independent_tangent (families h) i s hs z hz hn cov
    let _ : Smooth (j ≫ p) := SmoothOfRelativeDimension.smooth 1 _
    have he : red ≫ t = m ≫ j ≫ p := by
      rw [ht,← Category.assoc,hm]
      unfold y
      rw [Category.assoc,pullback.condition,← Category.assoc,hz,Category.id_comp]
    obtain ⟨v,hv,hv'⟩ := Jet.lift (j ≫ p) t m he
    exact (hno ⟨v ≫ j,by rw [← Category.assoc,hv,hm],by rw [Category.assoc,hv']⟩).elim
  obtain ⟨C⟩ := hC
  obtain ⟨r,hr,ha⟩ := node_principal h i C m s hs z hz hn hm
  exact ⟨Z,j,C,m,r,hj,hm,hr,ha,GRR.fundamental_injective ha⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
