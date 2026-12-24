import Papers.WP.Proof.Local.GenuineCutModuli.NativeMarkedSideAngularReadout

/-! The two canonically named lifted half-walls have a literal
transition in the original cofinite deck group, crossing opposite sides. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

open PrimitiveAxisBridge MarkedCut GlobalFactory
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.FermiCollar

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ e j, e ≠ j → Disjoint (Classes.trace Δ (κ e)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "K" => orderedCut Δ κ
local notation "g[" e ";" j "]" => sideDeck Δ κ hi hs hd hf β e j
local notation "C[" e ";" j "]" => cutComponent Δ K
  (GlobalFactory.lift Δ K ((componentEquiv Δ κ hi hs hd hf β).symm (sideIndex Δ κ hi hs hd hf β e j)))

/-- The original deck transition maps the entire signed first line to the
signed second line and places the two actual open chambers on opposite sides. -/
theorem original_native_signed_halfwall_transition (e : Fin r) :
    let d := g[e;1] * g[e;0]⁻¹
    (fun z : ℍ => d • z) '' axisLift Δ (κ e) g[e;0] = axisLift Δ (κ e) g[e;1] ∧
    Disjoint ((fun z : ℍ => d • z) '' C[e;0]) C[e;1] := by
  let d := g[e;1] * g[e;0]⁻¹
  have hAxis : (fun z : ℍ => d • z) '' axisLift Δ (κ e) g[e;0] = axisLift Δ (κ e) g[e;1] := by
    change (fun z : ℍ => d • z) '' ((fun z : ℍ => g[e;0] • z) '' range _) =
      (fun z : ℍ => g[e;1] • z) '' range _
    rw [image_image]
    apply image_congr
    intro z _
    rw [←mul_smul,show d * g[e;0] = g[e;1] by simp [d]]
  refine ⟨hAxis,disjoint_left.mpr ?_⟩
  rintro y ⟨x,hx,rfl⟩ hy
  let P := actualCutLiftFrame Δ (κ e) g[e;0]
  let Q := actualCutLiftFrame Δ (κ e) g[e;1]
  have hFrames : Q⁻¹ * (d : SL(2,ℝ)) = P⁻¹ := by
    unfold P Q actualCutLiftFrame d
    simp only [Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hRe : (Q⁻¹ • (d • x)).re = (P⁻¹ • x).re := by
    change (Q⁻¹ • ((d : SL(2,ℝ)) • x)).re = _
    rw [←mul_smul,hFrames]
  have h0 : 0 < (P⁻¹ • x).re := by
    simpa only [P,show finTwoEquiv (0 : Fin 2) = false from rfl,Bool.false_eq_true,ite_false] using
      marked_side_actual_frame_sign Δ κ hi hs hd hf β e 0 x hx
  have h1 : (Q⁻¹ • (d • x)).re < 0 := by
    simpa only [Q,show finTwoEquiv (1 : Fin 2) = true from rfl,ite_true] using
      marked_side_actual_frame_sign Δ κ hi hs hd hf β e 1 (d • x) hy
  exact h0.not_gt (hRe ▸ h1)

#print axioms original_native_signed_halfwall_transition

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
