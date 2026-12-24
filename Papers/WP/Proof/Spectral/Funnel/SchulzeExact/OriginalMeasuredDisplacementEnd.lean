import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredEndCutoffOperator
import Papers.WP.Proof.Geometry.ParabolicPreciseInvariance
import Papers.WP.Proof.Geometry.HyperbolicNormalizer
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! The actual narrow displacement tube, including its parabolic endpoint,
has exactly the model's cells and their original measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots

variable (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- Any actual deck identification in the narrow hyperbolic region is a power
of its primitive period. -/
theorem hyperbolic_displacement_identification_is_power
    (γ : G) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|)
    (hPrim : ∀ g : G, ∀ k : ℕ, 2 ≤ k → g^k ≠ γ)
    (ε : ℝ) (hε : ε ≤ 1/4)
    (g : G) (x : ℍ) (hx : x ∈ displacementRegion γ ε)
    (hy : (g : SL(2,ℝ)) • x ∈ displacementRegion γ ε) : ∃ n : ℤ, g = γ^n := by
  have h₁ : dist x ((γ : SL(2,ℝ)) • x) < 1/2 :=
    (show dist x ((γ : SL(2,ℝ)) • x) < 2*ε from hx).trans_le (by linarith)
  have h₂ : dist ((g : SL(2,ℝ)) • x)
      ((γ : SL(2,ℝ)) • ((g : SL(2,ℝ)) • x)) < 1/2 :=
    (show dist ((g : SL(2,ℝ)) • x) ((γ : SL(2,ℝ)) • ((g : SL(2,ℝ)) • x)) < 2*ε
      from hy).trans_le (by linarith)
  have h₃ : dist ((g : SL(2,ℝ)) • x)
      (((g*γ*g⁻¹ : G) : SL(2,ℝ)) • ((g : SL(2,ℝ)) • x)) < 1/2 := by
    change dist ((g : SL(2,ℝ)) • x) (((g : SL(2,ℝ)) * (γ : SL(2,ℝ)) * (g : SL(2,ℝ))⁻¹) •
      ((g : SL(2,ℝ)) • x)) < 1/2
    simpa only [mul_smul,inv_smul_smul,(isometry_smul ℍ (g : SL(2,ℝ))).dist_eq] using h₁
  have hC := deck_commute_of_small_displacement G γ (g*γ*g⁻¹) ((g : SL(2,ℝ)) • x) h₂ h₃
  have hG := commute_of_commute_conjugate_hyperbolic G g γ hγ hC
  exact (commute_iff_zpow_of_primitive_root G γ γ hγ hPrim 1 (by norm_num) (by simp) g).mp hG

private theorem cyclic_saturated_displacement_region (A : SL(2,ℝ)) (ε : ℝ) :
    OrbitSurface.projection (Subgroup.zpowers A) ⁻¹'
      (OrbitSurface.projection (Subgroup.zpowers A) '' displacementRegion A ε) =
      displacementRegion A ε := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff (Subgroup.zpowers A) y x).mp he
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
    change (g : SL(2,ℝ)) • y = x at hg
    rw [← hg,← hn]
    exact (zpow_mem_displacementRegion A ε n y).mpr hy
  · exact fun hx => ⟨x,hx,rfl⟩

/-- The same original subgroup map preserves the exact measured annular
region for a primitive hyperbolic period and for a primitive parabolic
period. The small displacement condition supplies the embedding. -/
theorem original_displacement_end_measurePreserving (γ : G) (hγ : γ ≠ 1)
    (hPrim : ∀ g : G, ∀ k : ℕ, 2 ≤ k → g^k ≠ γ)
    (ε : ℝ) (hε : ε ≤ 1/4) :
    let H := Subgroup.zpowers (γ : SL(2,ℝ))
    let hHG : H ≤ G := Subgroup.zpowers_le.mpr γ.property
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H G hHG
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H G hHG
    let V := displacementRegion γ ε
    MeasurePreserving (SubgroupLoops.inclusion H G hHG)
      ((OrbitSurface.area H).restrict (OrbitSurface.projection H '' V))
      ((OrbitSurface.area G).restrict (OrbitSurface.projection G '' V)) := by
  let H := Subgroup.zpowers (γ : SL(2,ℝ))
  let hHG : H ≤ G := Subgroup.zpowers_le.mpr γ.property
  let _ := SubgroupLoops.discrete_of_le H G hHG
  let _ := SubgroupLoops.free_of_le H G hHG
  let V := displacementRegion γ ε
  apply end_inclusion_measurePreserving H G hHG V (isOpen_displacementRegion γ ε)
    (cyclic_saturated_displacement_region γ ε)
  intro x hx y hy he
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff G x y).mp he
  have hGy : (g : SL(2,ℝ)) • x ∈ V := hg.symm ▸ hy
  have hPower : ∃ n : ℤ, g = γ^n := by
    rcases lt_or_eq_of_le (FreeLoops.abs_trace_ge_two G γ) with hHyp | hPar
    · exact hyperbolic_displacement_identification_is_power G γ hHyp hPrim ε hε g x hx hGy
    · exact parabolic_identification_is_power G γ hγ hPar.symm hPrim ε hε g x hx hGy
  obtain ⟨n,hn⟩ := hPower
  apply (OrbitSurface.projection_eq_iff H x y).mpr
  refine ⟨⟨(γ : SL(2,ℝ))^n,Subgroup.zpow_mem_zpowers _ _⟩,?_⟩
  change ((γ : SL(2,ℝ))^n) • x = y
  change (g : SL(2,ℝ)) • x = y at hg
  rw [hn,Subgroup.coe_zpow] at hg
  exact hg

end WP.V5.Spectral.SchulzeExact
