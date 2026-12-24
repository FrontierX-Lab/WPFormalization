import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginExactVisitAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOpenMarkedWindows

/-! A complete occupied marked visit provides the exact four circular
parameters for the original full-area angular integration. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The exact (c,R,a,b) inputs for a developed red strip, with its
cut window equal to the complete open abscissa interval of the visit. -/
def finiteOriginMarkedVisitStripGeometry (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (B : SL(2,ℝ)) (l u : ℝ) : Prop :=
  let c := redArcPhysicalCenter B
  let ρ := 1/|B 1 0|
  let a := Real.arccos ((u-c)/ρ)
  let b := Real.arccos ((l-c)/ρ)
  0 < ρ ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ Real.pi ∧
    redArcAbscissas c ρ a b = Ioo l u ∧
    EqOn (originRedHeight R.cusps.lift.group (finiteOriginUnitFrame t R))
      (redArcBottom c ρ) (redArcAbscissas c ρ a b)

private theorem finiteOrigin_marked_open_strip_from_tied_graph (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (B : SL(2,ℝ)) (hB : B 1 0 ≠ 0) (l u : ℝ) (hlu : l < u)
    (hWindow : ∀ x ∈ Ioo l u, ∃ z : ℍ, z.re = x ∧
      z ∈ frontier (originHeightCell R.cusps.lift.group (finiteOriginUnitFrame t R)) ∧
      (B • z).im = z.im) :
    finiteOriginMarkedVisitStripGeometry t R B l u := by
  let Δ := R.cusps.lift.group
  let P := finiteOriginUnitFrame t R
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let c := redArcPhysicalCenter B
  let ρ := 1/|B 1 0|
  let a := Real.arccos ((u-c)/ρ)
  let b := Real.arccos ((l-c)/ρ)
  have hρ : 0 < ρ := one_div_pos.mpr (abs_pos.mpr hB)
  have hPoint (x : ℝ) (hx : x ∈ Ioo l u) : ∃ z : ℍ, z.re = x ∧
      z.im = originRedHeight Δ P x ∧ (x-c)^2+z.im^2 = ρ^2 := by
    obtain ⟨z,hr,hz,hTie⟩ := hWindow x hx
    obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
    change z ∈ frontier (originHeightCell Δ P) at hz
    rw [frontier_originHeightCell_eq_red_graph Δ P p hp hForm] at hz
    change z.im = originRedHeight Δ P z.re at hz
    have he := redArc_circle_eq_of_actual_height_tie B hB z hTie
    change (z.re-c)^2+z.im^2 = ρ^2 at he
    rw [hr] at hz he
    exact ⟨z,hr,hz,he⟩
  have hDomain : Ioo l u ⊆ Icc (c-ρ) (c+ρ) := by
    intro x hx
    obtain ⟨z,_,_,he⟩ := hPoint x hx
    have h : |x-c| ≤ ρ := by
      apply (sq_le_sq₀ (abs_nonneg _) hρ.le).mp
      rw [sq_abs]
      linarith only [he,sq_nonneg z.im]
    obtain ⟨h₀,h₁⟩ := abs_le.mp h
    exact ⟨by linarith only [h₀],by linarith only [h₁]⟩
  have hClosed : Icc l u ⊆ Icc (c-ρ) (c+ρ) := by
    rw [←closure_Ioo hlu.ne]
    exact closure_minimal hDomain isClosed_Icc
  have hCos (x : ℝ) (hx : x ∈ Icc l u) : c+ρ*Real.cos (Real.arccos ((x-c)/ρ)) = x := by
    obtain ⟨h₀,h₁⟩ := hClosed hx
    have hL : -1 ≤ (x-c)/ρ := (le_div_iff₀ hρ).mpr (by linarith only [h₀])
    have hU : (x-c)/ρ ≤ 1 := (div_le_iff₀ hρ).mpr (by linarith only [h₁])
    rw [Real.cos_arccos hL hU,←mul_div_assoc]
    field_simp [hρ.ne']
    ring
  have hWindowEq : redArcAbscissas c ρ a b = Ioo l u := by
    change Ioo (c+ρ*Real.cos (Real.arccos ((l-c)/ρ)))
      (c+ρ*Real.cos (Real.arccos ((u-c)/ρ))) = _
    rw [hCos l ⟨le_rfl,hlu.le⟩,hCos u ⟨hlu.le,le_rfl⟩]
  have hab : a ≤ b := Real.antitone_arccos (div_le_div_of_nonneg_right
    (sub_le_sub_right hlu.le c) hρ.le)
  refine ⟨hρ,Real.arccos_nonneg _,hab,Real.arccos_le_pi _,hWindowEq,?_⟩
  intro x hx
  rw [hWindowEq] at hx
  obtain ⟨z,_,hZ,he⟩ := hPoint x hx
  change originRedHeight Δ P x = Real.sqrt (ρ^2-(x-c)^2)
  rw [←hZ,show ρ^2-(x-c)^2 = z.im^2 by linarith only [he],Real.sqrt_sq z.im_pos.le]

/-- The two actual red visits of an ordinary seam give exact angular
strip data in any marked original frames, including after placing them
in the final root period. -/
theorem actual_finite_ordinary_marked_visit_strip_geometry (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d δ ε : R.cusps.lift.group) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let B := T*S⁻¹
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I →
    (∀ l u : ℝ, l < u → finiteOriginOpenVisitOccupied t R v w d δ l u →
      finiteOriginMarkedVisitStripGeometry t R B l u) ∧
    (∀ l u : ℝ, l < u → finiteOriginOpenVisitOccupied t R v w d ε l u →
      finiteOriginMarkedVisitStripGeometry t R B⁻¹ l u) := by
  intro P G S T B hS hT
  obtain ⟨hB,hArc⟩ := actual_finite_ordinary_seam_marked_root_red_arc t R hN v w j k hSide d δ ε hS hT
  have hB' : B⁻¹ 1 0 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact neg_ne_zero.mpr hB
  have hST (z : ℍ) : B • (S • z) = T • z := by
    dsimp only [B]
    rw [mul_smul,inv_smul_smul]
  constructor
  · intro l u hlu hOcc
    apply finiteOrigin_marked_open_strip_from_tied_graph t R B hB l u hlu
    intro x hx
    obtain ⟨z,hz,hRed,hX⟩ := hOcc x hx
    exact ⟨S • z,hX,hRed,(hArc z hz.1).2.2⟩
  · intro l u hlu hOcc
    apply finiteOrigin_marked_open_strip_from_tied_graph t R B⁻¹ hB' l u hlu
    intro x hx
    obtain ⟨z,hz,hRed,hX⟩ := hOcc x hx
    refine ⟨T • z,hX,hRed,?_⟩
    have h := (hArc z hz.1).2.2
    rw [←hST z,inv_smul_smul]
    exact h.symm

end WP.V5.Brownian.BC
