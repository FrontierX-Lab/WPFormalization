import Papers.WP.Proof.Topology.PeriodCircleLoopGenerator
import Papers.WP.Proof.Topology.ActualMarkedCoreCircleLabels
import Papers.WP.Proof.Geometry.ActualCorePI1.Equivalence

/-! The actual signed periods of marked cusp and axis circles retain the
original deck element under the based covering equivalence. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set unitInterval
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CorePI1

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

/-- From a genuine periodic curve, one signed parameter interval is
a path to the corresponding actual matrix translate. -/
def periodicLinePath
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
    (C : Set ℍ) (hInv : Invariant D C)
    (a : ℝ → ℍ) (ha : Continuous a) (hAC : ∀ t, a t ∈ C)
    (γ : D) (r s : ℝ) (hStep : a (s + r) = γ • a s) :
    Path (⟨a s,hAC s⟩ : C) (translate D C hInv γ ⟨a s,hAC s⟩) :=
  ⟨⟨fun t => ⟨a (s + r * t.val),hAC _⟩,
    (ha.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))).subtype_mk _⟩,
   Subtype.ext (by simp),Subtype.ext (by
     change a (s + r * (1 : ℝ)) = γ • a s
     simpa only [mul_one] using hStep)⟩

/-- Every actual periodic parametrization projects to the original simple
period on its circle, with the actual deck endpoint retained. -/
theorem projected_periodicLinePath_parameter
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
    (C : Set ℍ) (hInv : Invariant D C)
    (a : ℝ → ℍ) (ha : Continuous a) (hAC : ∀ t, a t ∈ C)
    (γ : D) (r s : ℝ) (hStep : a (s + r) = γ • a s)
    (f : AddCircle r → Space D C)
    (hF : ∀ t : ℝ, (f (t : AddCircle r)).val = OrbitSurface.projection D (a t))
    (t : I) :
    projectedLoop D C hInv γ (periodicLinePath D C hInv a ha hAC γ r s hStep) t =
      f (WP.Topology.periodCircleLoop r s t) := by
  apply Subtype.ext
  exact (hF _).symm

end WP.V5.Stage1.CorePI1

namespace WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels

open ConvexDomain PrimitiveAxisBridge Axial FreeLoops WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.V5.Stage1.CorePI1
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Topology

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hi" => pieceDomain_invariant Δ F z
local notation "K" => ConnectedComponents (boundary Γ C)
local notation "J" => ParabolicCuspClass Γ
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "circleMap" => markedCircleMap Δ F hs hd z hz hf

/-- One actual axis period traverses the literal truncated-core mark and
moves the lift by precisely the original primitive cut generator. -/
theorem marked_axis_signed_period_is_actual_deck_loop (k : K) (s : ℝ) :
    let v := boundaryComponentLift Δ F hs hd z hz k
    let g : Γ := ⟨cutLiftGenerator Δ v.val.1.val v.val.2,
      cutLiftGenerator_mem_pieceGroup Δ F hs hd z hz v.val.1.val v.val.1.property v.val.2 v.property⟩
    let a := cutLiftAxis Δ v.val.1.val v.val.2
    ∃ (x : C) (p : Path x (translate Γ C hi g x)), x.val = a s ∧
      ∀ t : I, projectedLoop Γ C hi g p t =
        (circleMap ⟨.inl k,periodCircleLoop (physicalPeriod Δ F hs hd z hz k) s t⟩).val := by
  let v := boundaryComponentLift Δ F hs hd z hz k
  let γ := cutLiftGenerator Δ v.val.1.val v.val.2
  let g : Γ := ⟨γ,
    cutLiftGenerator_mem_pieceGroup Δ F hs hd z hz v.val.1.val v.val.1.property v.val.2 v.property⟩
  let a := cutLiftAxis Δ v.val.1.val v.val.2
  let r := physicalPeriod Δ F hs hd z hz k
  have hAC (t : ℝ) : a t ∈ C := by
    have hRange : a t ∈ range a := mem_range_self _
    rw [cutLiftAxis_range] at hRange
    exact (pieceDomain_closed Δ F z).frontier_subset (v.property hRange)
  have hStep : a (s + r) = g • a s :=
    (cutLiftGenerator_translates Δ v.val.1.val v.val.2 s).symm
  let p := periodicLinePath Γ C hi a (cutLiftAxis_isometry Δ v.val.1.val v.val.2).continuous
    hAC g r s hStep
  refine ⟨⟨a s,hAC s⟩,p,rfl,?_⟩
  intro t
  let f (u : AddCircle r) : Space Γ C := (circleMap ⟨.inl k,u⟩).val
  have hh (u : ℝ) : (f u).val = OrbitSurface.projection Γ (a u) :=
    physicalCircle_parameter Δ F hs hd z hz k u
  exact projected_periodicLinePath_parameter Γ C hi a
    (cutLiftAxis_isometry Δ v.val.1.val v.val.2).continuous hAC g r s hStep f hh t

/-- The original constant-height line above the marked cusp parameter. -/
def markedCuspLine (c : J) (s : ℝ) : ℍ :=
  let q := cuspClassShift Γ c
  let e := finiteCutCoreDepth Δ F z hz
  let Y := cuspCutHeight q e
  let a₀ : ℍ := ⟨⟨0,Real.exp Y⟩,Real.exp_pos _⟩
  cuspClassFrame Γ c • (s +ᵥ a₀)

private theorem markedCuspLine_continuous (c : J) :
    Continuous (markedCuspLine Δ F z hz c) := by
  unfold markedCuspLine
  apply (Homeomorph.smul (cuspClassFrame Γ c)).continuous.comp
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun s : ℝ => (s : ℂ) + _)
  fun_prop

private theorem markedCuspLine_projection (c : J) (s : ℝ) :
    (circleMap ⟨.inr c,(s : AddCircle (cuspClassShift Γ c))⟩).val.val =
      OrbitSurface.projection Γ (markedCuspLine Δ F z hz c s) := by
  let γ := (cuspClassPrimitive Γ c).val
  let P := cuspClassFrame Γ c
  let q := cuspClassShift Γ c
  let e := finiteCutCoreDepth Δ F z hz
  let Φ := parabolicQuotientHomeomorph P γ q (cuspClassFrame_form Γ c)
  let y := markedCuspLine Δ F z hz c s
  have hC : Φ (OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) y) =
      ((s : AddCircle q),cuspCutHeight q e) := by
    rw [parabolicQuotientHomeomorph_projection]
    change (((horizontalCoordinates (P⁻¹ • y)).1 : AddCircle q),
      (horizontalCoordinates (P⁻¹ • y)).2) = _
    simp [y,markedCuspLine,P,q,e,horizontalCoordinates]
  change (finiteCutDepthHorocycle Δ F z hz hf hs hd e (finiteCutCoreDepth_pos Δ F z hz)
    le_rfl c (s : AddCircle q)).val = _
  rw [finiteCutDepthHorocycle_coe]
  change cuspInclusion Γ γ (Φ.symm ((s : AddCircle q),cuspCutHeight q e)) = _
  rw [←hC,Φ.symm_apply_apply]
  rfl

private theorem markedCuspLine_step (c : J) (s : ℝ) :
    markedCuspLine Δ F z hz c (s+cuspClassShift Γ c) =
      (cuspClassPrimitive Γ c).val • markedCuspLine Δ F z hz c s := by
  let γ := (cuspClassPrimitive Γ c).val
  let P := cuspClassFrame Γ c
  let q := cuspClassShift Γ c
  let e := finiteCutCoreDepth Δ F z hz
  let Y := cuspCutHeight q e
  let a₀ : ℍ := ⟨⟨0,Real.exp Y⟩,Real.exp_pos _⟩
  change P • ((s + q) +ᵥ a₀) = (γ : SL(2, ℝ)) • (P • (s +ᵥ a₀))
  have hConj : P * inFrame P γ = (γ : SL(2, ℝ)) * P := by
    simp only [inFrame]
    group
  rw [←mul_smul,←hConj,mul_smul,signed_unipotent_action _ _ (cuspClassFrame_form Γ c),
    vadd_vadd,add_comm q s]

/-- One signed marked horocycle period in the original compact core is
the projection of a path to its actual primitive parabolic translate. -/
theorem marked_cusp_signed_period_is_actual_deck_loop (c : J) (s : ℝ) :
    let a := markedCuspLine Δ F z hz c
    let γ := (cuspClassPrimitive Γ c).val
    let r := cuspClassShift Γ c
    ∃ (x : C) (p : Path x (translate Γ C hi γ x)), x.val = a s ∧
      ∀ t : I, projectedLoop Γ C hi γ p t =
        (circleMap ⟨.inr c,periodCircleLoop r s t⟩).val := by
  let a := markedCuspLine Δ F z hz c
  let γ := (cuspClassPrimitive Γ c).val
  let r := cuspClassShift Γ c
  let f (u : AddCircle r) : Space Γ C := (circleMap ⟨.inr c,u⟩).val
  have hh (u : ℝ) : (f u).val = OrbitSurface.projection Γ (a u) :=
    markedCuspLine_projection Δ F hs hd z hz hf c u
  have hAC (u : ℝ) : a u ∈ C := by
    have hu : OrbitSurface.projection Γ (a u) ∈ imageDomain Γ C := hh u ▸ (f u).property
    change a u ∈ OrbitSurface.projection Γ ⁻¹' imageDomain Γ C at hu
    rwa [preimage_imageDomain Γ C hi] at hu
  let p := periodicLinePath Γ C hi a (markedCuspLine_continuous Δ F z hz c) hAC γ r s
    (markedCuspLine_step Δ F z hz c s)
  refine ⟨⟨a s,hAC s⟩,p,rfl,?_⟩
  exact projected_periodicLinePath_parameter Γ C hi a
      (markedCuspLine_continuous Δ F z hz c) hAC γ r s (markedCuspLine_step Δ F z hz c s) f hh

/-- The genuine primitive axis at a physical boundary component. -/
def markedBoundaryPrimitiveAxis (k : K) : PrimitiveAxis (DeckGroup Γ) univ :=
  let v := boundaryComponentLift Δ F hs hd z hz k
  cutLiftPrimitiveAxis Δ F hs hd z hz v.val.1.val v.val.1.property v.val.2 v.property

/-- The original primitive matrix element at the physical or cusp mark. -/
def markedEndDeck (i : markedIndex Δ F z) : Γ :=
  Sum.elim (fun k => (deckEquiv Γ).symm
    (markedBoundaryPrimitiveAxis Δ F hs hd z hz k).deck)
    (fun c => (cuspClassPrimitive Γ c).val) i

/-- Every exact marked circle period gives the actual associated generator
and starts at the original projection of its chosen lift point. -/
theorem marked_period_is_original_deck_loop (i : markedIndex Δ F z) (s : ℝ) :
    let γ := markedEndDeck Δ F hs hd z hz i
    let r := markedPeriod Δ F hs hd z hz i
    ∃ (x : C) (p : Path x (translate Γ C hi γ x)),
      ∀ t : I, projectedLoop Γ C hi γ p t =
        (circleMap ⟨i,periodCircleLoop r s t⟩).val := by
  cases i with
  | inl k =>
      obtain ⟨x,p,_,h⟩ := marked_axis_signed_period_is_actual_deck_loop Δ F hs hd z hz hf k s
      simp only [markedEndDeck,Sum.elim_inl,markedBoundaryPrimitiveAxis,cutLiftPrimitiveAxis,
        MulEquiv.symm_apply_apply,markedPeriod]
      exact ⟨x,p,h⟩
  | inr c =>
      obtain ⟨x,p,_,h⟩ := marked_cusp_signed_period_is_actual_deck_loop Δ F hs hd z hz hf c s
      exact ⟨x,p,h⟩

end WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels
