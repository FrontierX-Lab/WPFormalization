import Papers.WP.Proof.Geometry.DisjointParabolicCusps
import Papers.WP.Proof.Geometry.ParabolicNormalizer

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ShortCollarSelection
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicThin
open scoped UpperHalfPlane MatrixGroups

/-- Hyperbolic and nontrivial parabolic actual deck movers cannot both
move the SAME point by less than the genuine half-unit threshold. -/
theorem hyperbolic_parabolic_small_disjoint (Γ:Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a b:Γ)
    (ha:2< |Matrix.trace (a:SL(2,ℝ)).val|)
    (hb:|Matrix.trace (b:SL(2,ℝ)).val|=2) (hbne:b≠1):
    Disjoint {z:ℍ|dist z ((a:SL(2,ℝ)) • z)<1/2}
      {z:ℍ|dist z ((b:SL(2,ℝ)) • z)<1/2}:=by
  apply Set.disjoint_left.mpr
  intro z hza hzb
  have hc:=deck_commute_of_small_displacement Γ a b z hza hzb
  have hconj:a*b*a⁻¹=b:=by rw [hc.eq];group
  apply not_commute_conjugate_parabolic_hyperbolic Γ a b ha hb hbne
  rw [hconj]

/-- Projecting to the genuine quotient does not destroy the separation:
the companion is conjugated by the actual equality-of-projections deck. -/
theorem projected_hyperbolic_parabolic_small_disjoint (Γ:Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a b:Γ)
    (ha:2< |Matrix.trace (a:SL(2,ℝ)).val|)
    (hb:|Matrix.trace (b:SL(2,ℝ)).val|=2) (hbne:b≠1):
    Disjoint (OrbitSurface.projection Γ '' {z:ℍ|dist z ((a:SL(2,ℝ)) • z)<1/2})
      (OrbitSurface.projection Γ '' {z:ℍ|dist z ((b:SL(2,ℝ)) • z)<1/2}):=by
  apply Set.disjoint_left.mpr
  rintro p ⟨x,hx,hxp⟩ ⟨y,hy,hyp⟩
  obtain ⟨g,hg⟩:=(OrbitSurface.projection_eq_iff Γ x y).mp (hxp.trans hyp.symm)
  change (g:SL(2,ℝ)) • x=y at hg
  let c:Γ:=g⁻¹*b*g
  have hcne:c≠1:=by
    intro h
    have he:b=g*c*g⁻¹:=by dsimp [c];group
    rw [h] at he
    simp only [mul_one,mul_inv_cancel] at he
    exact hbne he
  have hctrace:|Matrix.trace (c:SL(2,ℝ)).val|=2:=by
    change |Matrix.trace (inFrame (g:SL(2,ℝ)) (b:SL(2,ℝ))).val|=2
    rw [trace_inFrame]
    exact hb
  have hcx:dist x ((c:SL(2,ℝ)) • x)<1/2:=by
    have hd:=(isometry_smul ℍ (g:SL(2,ℝ))).dist_eq x ((c:SL(2,ℝ)) • x)
    have hpoint:(g:SL(2,ℝ)) • ((c:SL(2,ℝ)) • x)=(b:SL(2,ℝ)) • y:=by
      change (g:SL(2,ℝ)) • (((g:SL(2,ℝ))⁻¹*(b:SL(2,ℝ))*(g:SL(2,ℝ))) • x)=_
      simp only [mul_smul,smul_inv_smul]
      rw [hg]
    rw [hpoint,hg] at hd
    rw [←hd]
    exact hy
  exact Set.disjoint_left.mp (hyperbolic_parabolic_small_disjoint Γ a c ha hctrace hcne) hx hcx

/-- Every full original cusp displacement region at e<=1/4 is separated
from every actual hyperbolic half-unit mover region. No finite-type,
primitive, numerical genus or separately asserted collar/cusp field is used. -/
theorem projected_hyperbolic_cusp_disjoint (Γ:Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a b:Γ)
    (ha:2< |Matrix.trace (a:SL(2,ℝ)).val|)
    (hb:|Matrix.trace (b:SL(2,ℝ)).val|=2) (hbne:b≠1)
    (e:ℝ) (he:e≤1/4):
    Disjoint (OrbitSurface.projection Γ '' {z:ℍ|dist z ((a:SL(2,ℝ)) • z)<1/2})
      (cuspRegion Γ e b):=by
  apply (projected_hyperbolic_parabolic_small_disjoint Γ a b ha hb hbne).mono_right
  apply Set.image_mono
  intro z hz
  change dist z ((b:SL(2,ℝ)) • z)<2*e at hz
  change dist z ((b:SL(2,ℝ)) • z)<1/2
  linarith
end WP.V5.Spectral.ShortCollarSelection
