import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeBranchNormal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeOrigin

/-! The two-term presentation and normal parameter change at every actual atlas node. -/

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

open GRR

set_option maxHeartbeats 1300000 in
-- Instantiate the coefficient localization selected for this singular point.
theorem smoothing_resolution (s : k ⟶ (families h i).base) (hs : s ≫ (families h i).ground = 𝟙 _)
    (z : k ⟶ pullback (p) s) (hz : z ≫ pullback.snd (p) s = 𝟙 _)
    (hn : ¬ SmoothAt (pullback.snd (p) s) (z o)) :
    ∃ (Z : Scheme.{0}) (j : Z ⟶ (F).prestable.curve)
      (C : ActualRelativeStandardNodeChart (p) j) (m : k ⟶ Z) (r : C.coeff),
      Etale j ∧ m ≫ j = z ≫ pullback.fst (p) s ∧ pull (special C m) r ≠ 0 ∧
        let S := Localization.Away r
        let a := algebraMap C.coeff S C.smoothing
        ∀ (B : Type) [CommRing B] [Algebra S B] (c : ActualAffineRelativeNodeChartMaps S S B),
          c.smoothing = a →
          Function.Injective (branchTop c) ∧ Function.Exact (branchTop c) (branchForms c) ∧
          Function.Surjective (branchForms c) ∧ Function.Bijective (conormal c) ∧
          ∀ (L : Type) [CommRing L] (d : ActualAffineRelativeNodeChartMaps S L B),
            ∃ u v q t : B, u * GRR.x c + v * GRR.y c = GRR.x d ∧
              q * GRR.x c + t * GRR.y c = GRR.y d ∧
              IsUnit (Ideal.Quotient.mk (singular c) (u * t + v * q)) ∧
              parameter d - (u * t + v * q) * parameter c ∈ (singular c) ^ 3 := by
  obtain ⟨Z,j,C,m,r,hj,hm,hr,ha,_⟩ := node_atlas h i s hs z hz hn
  let S := Localization.Away r
  refine ⟨Z,j,C,m,r,hj,hm,hr,?_⟩
  intro _ _ B _ _ c hc
  have hb : c.smoothing ∈ nonZeroDivisors S := by rw [hc]; exact ha
  obtain ⟨h₁,h₂,h₃⟩ := cotangent_resolution c hb
  refine ⟨h₁,h₂,h₃,conormal_bijective c hb,?_⟩
  intro L _ d
  exact normal_change c d hb ((algebraMap S B).comp
    ((algebraMap C.coeff S).comp (pull (C.v ≫ (families h i).ground))))

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
