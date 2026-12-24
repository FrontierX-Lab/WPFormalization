import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalCornerWord

/-! A returning arc determines the exact pair of disjoint based simple walks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods



open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.GeodesicNeighborhood WP.V5.Stage1.LeafNeighborhood
open WP.External.ShortLoopStraighteningGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed.Trinion.Walk
open scoped unitInterval

variable [DiscreteTopology G] [IsCancelSMul G ℍ]
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection G

theorem ribbon_pair (u a : ℝ → ℍ) (hu : Isometry u) (ha : Isometry a)
    (L t T : ℝ) (ht : 0 < t) (ht' : t < L) (hT : 0 < T)
    (b q : G) (h0 : a 0 = u 0) (h1 : a T = b • u t)
    (hh : ∀ r, u (r + L) = q • u r) (hInj : InjOn (π ∘ u) (Ico 0 L))
    (hArc : InjOn (π ∘ a) (Icc 0 T)) (hAway : ∀ r ∈ Ioo 0 T, π (a r) ∉ range (π ∘ u))
    (P₀ P₁ : SL(2, ℝ)) (s : ℝ)
    (hu₀ : ∀ r, u r = conjugateAxis P₀ (s + r))
    (hu₁ : ∀ r, b • u r = conjugateAxis P₁ (s + r))
    (hs₀ : ∀ r ∈ Ioo 0 T, (P₀⁻¹ • a r).re < 0)
    (hs₁ : ∀ r ∈ Ioo 0 T, (P₁⁻¹ • a r).re < 0) :
    ∃ (w : Loop G b) (v : Loop G (b * q)), Disjoint w.trace v.trace := by
  have h₀ := congrArg π h0
  have h₁ := (congrArg π h1).trans (OrbitSurface.projection_smul G b _)
  have hv : u L = q • u 0 := by simpa only [zero_add] using hh 0
  have h₂ := (congrArg π hv).trans (OrbitSurface.projection_smul G q _)
  have hPer : Function.Periodic (π ∘ u) L := fun r =>
    (congrArg π (hh r)).trans (OrbitSurface.projection_smul G q _)
  obtain ⟨N,D,M,_,_,_,_,_,e,he⟩ := exists_actual_oriented_returning_boundary_cycles
    G u a hu ha L t T ht ht' hT hPer hInj hArc h₀ h₁ hAway P₀ P₁ s (s+t)
    (by rw [h0,hu₀,add_zero])
    (h1.trans (hu₁ t)) (fun r => by rw [←hu₀]) (fun r => by
      rw [add_assoc,←hu₁]
      exact OrbitSurface.projection_smul G b _)
    hs₀ (fun r hr => hs₁ (T-r) ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩)
    univ isOpen_univ (subset_univ _)
  obtain ⟨f,g,hf,hg,hd,hf',hg'⟩ := paired (π ∘ u) (π ∘ a)
    ((OrbitSurface.continuous_projection G).comp hu.continuous)
    ((OrbitSurface.continuous_projection G).comp ha.continuous)
    L t T h₀ h₁ h₂ N D M e he
  obtain ⟨w,hw⟩ := corner_word u a hu.continuous ha.continuous T t 0 b 1 h0 h1
    (one_smul _ _).symm h₀ h₁ rfl f hf hf'
  have hW : ∃ w : Loop G b, w.trace ⊆ f.trace := by
    rw [←mul_one b]
    exact ⟨w,hw⟩
  obtain ⟨w,hw⟩ := hW
  obtain ⟨v,hv'⟩ := corner_word u a hu.continuous ha.continuous T t L b q h0 h1 hv
    h₀ h₁ h₂ g hg hg'
  exact ⟨w,v,hd.mono hw hv'⟩

end WP.Geometry.HyperbolicGaps.Normal
