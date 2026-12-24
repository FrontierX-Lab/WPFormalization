import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizablePlots
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingTail
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation

/-! A short cusp loop outside a bounded affine neighbourhood yields another on its rim. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology Set

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale Brody
variable {I : Type} {X Y W : Scheme.{0}} [IsAffine W]
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable (p : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType p]
    (r : W ⟶ X) [IsOpenImmersion r] (B : ℝ)

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods.Filling
local notation "SL₂" => SL(2, ℝ)

variable (Γ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ
local notation "centre" a:max => newPoint Γ (Quotient.mk (parabolicCuspSetoid Γ) a)

theorem towards (a : primitiveParabolics Γ) {U : Set (FilledPoint Γ)}
    (hu : U ∈ 𝓝 (centre a)) {d : ℝ} (hd : 0 < d) :
    ∃ z ∈ displacementRegion a.val d, oldPoint Γ (π₀ z) ∈ U := by
  obtain ⟨b,hb,h⟩ := Developing.centre_tail _ hu
  rw [cuspClassRegionAt_mk] at h
  let t := min (min b d) (1/4)
  obtain ⟨_,⟨z,hz,rfl⟩⟩ := cuspRegion_nonempty Γ t
    (lt_min (lt_min hb hd) (by norm_num)) (min_le_right _ _) _ a.property
  have le' (s : ℝ) (ht : t ≤ s) : z ∈ displacementRegion a.val s := by
    change dist z ((a.val : SL₂) • z) < 2*s
    exact lt_of_lt_of_le hz (mul_le_mul_of_nonneg_left ht (by norm_num))
  exact ⟨z,le' d ((min_le_left _ _).trans (min_le_right _ _)),
    h _ ⟨z,le' b ((min_le_left _ _).trans (min_le_left _ _)),rfl⟩⟩

variable [IsAffine Y] (f : X ⟶ Y) [IsSeparated f]

include f in
theorem cross_cusp (a : primitiveParabolics Γ) (F : FilledPoint Γ → Point X)
    (hf : ∀ x, Converges F (𝓝 x) (F x)) (ha : ∀ x, F x ≫ p = 𝟙 _)
    (z : ℍ) (hz : F (oldPoint Γ (π₀ z)) ∉ box p r B) (hm : F (centre a) ∈ box p r B) :
    ∃ w : ℍ, dist w ((a.val : SL₂) • w) < 2 * dist z ((a.val : SL₂) • z) ∧
      F (oldPoint Γ (π₀ w)) ∈ box p r (B+1) ∧ F (oldPoint Γ (π₀ w)) ∉ box p r B := by
  let d := dist z ((a.val : SL₂) • z)
  have hd : 0 < d := dist_pos.mpr fun he =>
    a.property.1 (IsCancelSMul.right_cancel a.val 1 z (he.symm.trans (one_smul _ _).symm))
  have hu : F ⁻¹' box p r B ∈ 𝓝 (centre a) := box_near p r B (hf _) hm
  obtain ⟨v,hv,hv'⟩ := towards Γ a hu hd
  obtain ⟨P,q,hq,hP⟩ := exists_nonzero_parabolic_frame Γ a.val a.property
  have hs := FiniteCut.parabolic_displacement_preconnected P _ q d hq hd hP
  have hc := (oldPoint_isOpenEmbedding Γ).continuous.comp (OrbitSurface.continuous_projection Γ)
  have hz' : z ∈ displacementRegion a.val d := show d < 2*d by linarith
  exact cross_box p r B f hs (fun w => F (oldPoint Γ (π₀ w)))
    (fun x => (hf _).along (hc.tendsto x)) (fun _ => ha _) hv hz' hv' hz

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
