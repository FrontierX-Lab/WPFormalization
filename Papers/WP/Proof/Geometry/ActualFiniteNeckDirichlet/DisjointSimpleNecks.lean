import Papers.WP.Proof.Geometry.ActualFiniteNeckDirichlet.FiniteNeckEnergy
import Papers.WP.Proof.Geometry.AmbientDisjointCollars

/-! Original simple-loop geometry supplies mutually disjoint PHYSICAL collar
images. A desired energy inequality is never a geometric input. -/

noncomputable section

open MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.External.ShortLoopStraighteningGeometry

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
theorem infDist_projection_image_le (z : ℍ) (s : Set ℍ) (hs : s.Nonempty) :
    infDist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ '' s) ≤ infDist z s := by
  apply (isGLB_infDist hs).2
  rintro _ ⟨w, hw, rfl⟩
  have hmem : OrbitSurface.projection Γ w ∈ OrbitSurface.projection Γ '' s := ⟨w, hw, rfl⟩
  exact (infDist_le_dist_of_mem hmem).trans (OrbitSurface.dist_projection_le Γ z w)

omit [IsCancelSMul Γ ℍ] in
theorem actualCollarImage_subset_standard_tube (gamma : Γ)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (R : ℝ)
    (hwidth : R ≤ Real.arsinh
      (1 / Real.sinh (translationLength (gamma : SL(2, ℝ)) / 2))) :
    actualCollarImage Γ (conjugator gamma hgamma) (translationLength gamma) R ⊆
      {p | infDist p (OrbitSurface.projection Γ '' range (hyperbolicAxis gamma hgamma)) <
        Real.arsinh (1 / Real.sinh (translationLength (gamma : SL(2, ℝ)) / 2))} := by
  rintro _ ⟨z, ⟨w, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
  have h := infDist_projection_image_le Γ
    (conjugator gamma hgamma • fermiPoint p.1 (translationLength gamma * p.2))
    (range (hyperbolicAxis gamma hgamma)) (range_nonempty _)
  rw [conjugated_fermi_axis_distance] at h
  exact h.trans_lt ((abs_lt.mpr hp.1).trans_le hwidth)

/-- Actual period strips inherit disjointness from the independently proved
original standard-collar separation theorem. -/
theorem actual_simple_neck_images_disjoint
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (F G : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hG : ∀ t, OrbitSurface.projection Γ (G t) = g.map t)
    (gamma delta : Γ) (hendF : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hendG : G 1 = (delta : SL(2, ℝ)) • G 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    (hdelta : 2 < |Matrix.trace (delta : SL(2, ℝ)).val|)
    (hd : Disjoint (OrbitSurface.projection Γ '' range (hyperbolicAxis gamma hgamma))
      (OrbitSurface.projection Γ '' range (hyperbolicAxis delta hdelta)))
    (R S : ℝ)
    (hR : R ≤ Real.arsinh (1 / Real.sinh (translationLength (gamma : SL(2, ℝ)) / 2)))
    (hS : S ≤ Real.arsinh (1 / Real.sinh (translationLength (delta : SL(2, ℝ)) / 2))) :
    Disjoint (actualCollarImage Γ (conjugator gamma hgamma) (translationLength gamma) R)
      (actualCollarImage Γ (conjugator delta hdelta) (translationLength delta) S) :=
  (simple_lifts_standard_collars_disjoint Γ f g hf hg F G hF hG gamma delta
    hendF hendG hgamma hdelta hd).mono
      (actualCollarImage_subset_standard_tube Γ gamma hgamma R hR)
      (actualCollarImage_subset_standard_tube Γ delta hdelta S hS)

end WP.V5.Stage1.FermiCollar
