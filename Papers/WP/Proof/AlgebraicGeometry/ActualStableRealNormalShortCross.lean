import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalShortTight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalShortPtolemy

/-! Crossed chords cannot both have small separation. -/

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


namespace Short

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)


local notation "m" => matrix o ho i
local notation "w" g:max => move hG g i

include hc hv hb hx in
theorem pair_min {g k : G} (hn : w g ≠ w k) :
    lower x ≤ size ((m g)⁻¹ * m k) := by
  rw [matrix_inv,← matrix_mul]
  apply min_size hG o ho i hc hv hb hx
  intro he
  apply hn
  exact (congrArg (move hG g) he).trans (by rw [← move_mul,mul_inv_cancel_left])

include hc hv hb hx in
omit [IsCancelSMul G ℍ] in
theorem ordered_size {a b c : G} (ha : i ≠ w a) (hb' : i ≠ w b) (hc' : i ≠ w c)
    (h₁ : beforeWall o ho i (w a) (w b)) (h₂ : beforeWall o ho i (w b) (w c)) :
    size (m a) * size ((m b)⁻¹ * m c) + size (m c) * size ((m a)⁻¹ * m b) ≤
      size (m b) * size ((m a)⁻¹ * m c) := by
  obtain ⟨A,hA,ha'⟩ := matrix_aligned hG o ho i hc hv hb hx a ha
  obtain ⟨B,hB,hb''⟩ := matrix_aligned hG o ho i hc hv hb hx b hb'
  obtain ⟨C,hC,hc''⟩ := matrix_aligned hG o ho i hc hv hb hx c hc'
  rw [size_same hA,size_same hB,size_same hC,size_same (hB.inv.mul hC),
    size_same (hA.inv.mul hB),size_same (hA.inv.mul hC)]
  apply ptolemy ha' hc''
  · apply direct_order ha' hb''
    simp only [beforeWall,direct_shadow hG o ho i hc hv a hA ha',
      direct_shadow hG o ho i hc hv b hB hb''] at h₁
    exact h₁
  apply direct_order hb'' hc''
  simp only [beforeWall,direct_shadow hG o ho i hc hv b hB hb'',
    direct_shadow hG o ho i hc hv c hC hc''] at h₂
  exact h₂

include hc hv hb hx in
theorem no_cross {a b c : G} (ha : i ≠ w a) (hb' : i ≠ w b) (hc' : i ≠ w c)
    (hab : w a ≠ w b) (hcb : w c ≠ w b)
    (h₁ : beforeWall o ho i (w a) (w b)) (h₂ : beforeWall o ho i (w b) (w c))
    (h : size (m b) ^ 2 < 2 * lower x ^ 2)
    (he : size ((m a)⁻¹ * m c) = size (m b)) : False := by
  have H := ordered_size hG o ho i hc hv hb hx ha hb' hc' h₁ h₂
  rw [he,← sq] at H
  have hL := (lower_pos x).le
  have ha' := min_size hG o ho i hc hv hb hx ha
  have hc'' := min_size hG o ho i hc hv hb hx hc'
  have h₃ := mul_le_mul ha' (pair_min hG o ho i hc hv hb hx hcb.symm) hL (hL.trans ha')
  have h₄ := mul_le_mul hc'' (pair_min hG o ho i hc hv hb hx hab) hL (hL.trans hc'')
  linarith

end Short

end WP.Geometry.HyperbolicGaps.Normal
