import Papers.WP.Proof.Local.MarkedReference.ActualEndCyclicLift
import Papers.WP.Proof.Geometry.HyperbolicPositiveLength
import Papers.WP.Proof.Topology.Annulus.ClosedLoopClasses

/-! Select the true original horocycle so far down a reference cusp
that a homeomorphism carries it into its prescribed genuine target end. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis (inFrame)
open WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation (horizontal horizontal_endpoints horizontal_lipschitz)
open WP.Topology.SimpleLoopPrimitive (mapLoop)
open PrimitiveAxisBridge FiniteCut PhysicalCuspLabels

variable (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
variable (e : ℝ) (he : 0 < e) (heq : e < 1/4)
variable (c : ParabolicCuspClass G)

local notation "γ" => (cuspClassPrimitive G c).val
local notation "P" => cuspClassFrame G c
local notation "q" => cuspClassShift G c
local notation "a" => cuspCutHeight q e
local notation "hform" => cuspClassFrame_form G c
local notation "S" => actualClosedCuspCylinders G e he heq

/-- The radial coordinate of an original cusp point is its logarithmic
height above the original cutoff, in the same chosen primitive frame. -/
theorem actualClosedCuspCylinder_radial_of_projection (z : ℍ)
    (hz : a ≤ (cuspCoordinates P z).2) :
    ∃ p : (S).ends c, p.val = OrbitSurface.projection G z ∧
      (((S).chart c) p).1.val = (cuspCoordinates P z).2 - a := by
  let t : AddCircle q × Ici a := (((cuspCoordinates P z).1 : ℝ),⟨_,hz⟩)
  let E := parabolicQuotientHomeomorph P γ q hform
  let T := actualClosedTailHomeomorph G γ (cuspClassPrimitive G c).property P q hform
    (cuspClassShift_ne_zero G c) e he heq
  let A := Homeomorph.setCongr (congrArg closure (cuspClassRegionAt_representative G e c))
  let p : (S).ends c := A.symm (T t)
  refine ⟨p,?_,?_⟩
  · change (T t).val = OrbitSurface.projection G z
    rw [actualClosedTailHomeomorph_coe]
    change cuspInclusion G γ (E.symm (E (OrbitSurface.projection _ z))) =
      OrbitSurface.projection G z
    rw [E.symm_apply_apply,cuspInclusion_projection]
  · change ((T.symm (A p)).2 : ℝ) - a = _
    change ((T.symm (A (A.symm (T t)))).2 : ℝ) - a = _
    rw [A.apply_symm_apply,T.symm_apply_apply]

/-- Arbitrarily deep actual closed horocycles have original primitive
lifted endpoint and stay above the requested original radial value. -/
theorem actual_cusp_horocycle_above (R : ℝ) :
    ∃ (f : ClosedLoop (OrbitSurface G)) (F : C(unitInterval,ℍ)),
      OrbitSurface.projection G ∘ F = f.map ∧ F 1 = (γ : SL(2,ℝ)) • F 0 ∧
      ∀ t, ∃ p : (S).ends c, p.val = f.map t ∧ R ≤ (((S).chart c) p).1.val := by
  let l := a + max R 0
  let y := Real.exp l
  have hy : 0 < y := Real.exp_pos _
  have hAct (w : ℍ) : (γ : SL(2,ℝ)) • (P • w) = P • (unipotent q • w) := by
    apply (isometry_smul ℍ P⁻¹).injective
    change P⁻¹ • ((γ : SL(2,ℝ)) • (P • w)) = P⁻¹ • (P • (unipotent q • w))
    rw [inv_smul_smul,← mul_smul,← mul_smul]
    change inFrame P (γ : SL(2,ℝ)) • w = unipotent q • w
    rw [signed_unipotent_action _ q hform,unipotent_smul]
  let f := parabolicLoop G γ P q hAct y hy
  let F : C(unitInterval,ℍ) :=
    ⟨fun t => P • horizontal q y hy t.val,
      (isometry_smul ℍ P).continuous.comp ((horizontal_lipschitz q y hy).continuous.comp continuous_subtype_val)⟩
  refine ⟨f,F,rfl,?_,fun t => ?_⟩
  · change P • horizontal q y hy 1 = (γ : SL(2,ℝ)) • (P • horizontal q y hy 0)
    rw [horizontal_endpoints]
    exact (hAct _).symm
  · have hHeight : (cuspCoordinates P (F t)).2 = l := by
      change Real.log (P⁻¹ • (P • horizontal q y hy t.val)).im = l
      rw [inv_smul_smul]
      exact Real.log_exp l
    have hz : a ≤ (cuspCoordinates P (F t)).2 := by
      rw [hHeight]
      exact le_add_of_nonneg_right (le_max_right R 0)
    obtain ⟨p,hp,hr⟩ := actualClosedCuspCylinder_radial_of_projection G e he heq c (F t) hz
    refine ⟨p,hp,?_⟩
    rw [hr,hHeight]
    exact (le_max_left R 0).trans_eq (by unfold l; ring)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "D" => pieceGroup Δ F z
local notation "J" => markedIndex Δ F z

/-- A genuine end-transporting homeomorphism carries the original cusp
generator to the original cusp or physical generator, with the only
ambiguities being conjugacy and reversal. It suffices to match deep tails. -/
theorem lift_transports_actual_closed_end_generator (i : J)
    (h : OrbitSurface G ≃ₜ OrbitSurface D) (L : ℍ ≃ₜ ℍ) (A : G ≃* D)
    (hL : ∀ x, OrbitSurface.projection D (L x) = h (OrbitSurface.projection G x))
    (hA : ∀ (b : G) x, L (b • x) = A b • L x)
    (R : ℝ) (hEnd : ∀ p : (S).ends c, R ≤ (((S).chart c) p).1.val →
      h p.val ∈ actualTargetClosedEndSets Δ F hs hd z hz i) :
    let d := markedEndDeck Δ F hs hd z hz i
    ∃ b : D, A γ = b * d * b⁻¹ ∨ A γ = b * d⁻¹ * b⁻¹ := by
  let d := markedEndDeck Δ F hs hd z hz i
  obtain ⟨g,U,hU,hUE,hAbove⟩ := actual_cusp_horocycle_above G e he heq c R
  let g' := mapLoop ⟨h,h.continuous⟩ g
  let U' : C(unitInterval,ℍ) := (⟨L,L.continuous⟩ : C(ℍ,ℍ)).comp U
  have hU' : OrbitSurface.projection D ∘ U' = g'.map := by
    funext t
    change OrbitSurface.projection D (L (U t)) = h (g.map t)
    rw [hL,show OrbitSurface.projection G (U t) = g.map t from congrFun hU t]
  have hUE' : U' 1 = (A γ : SL(2,ℝ)) • U' 0 := by
    change L (U 1) = A γ • L (U 0)
    rw [hUE]
    exact hA γ (U 0)
  obtain ⟨M,hM⟩ := actual_target_closed_end_factors_cyclic Δ F hs hd z hz i
  have hi (t : unitInterval) : g'.map t ∈ actualTargetClosedEndSets Δ F hs hd z hz i := by
    obtain ⟨p,hp,hR⟩ := hAbove t
    change h (g.map t) ∈ actualTargetClosedEndSets Δ F hs hd z hz i
    rw [← hp]
    exact hEnd p hR
  let v : ClosedLoop (actualTargetClosedEndSets Δ F hs hd z hz i) :=
    ⟨⟨fun t => ⟨g'.map t,hi t⟩,g'.map.continuous.subtype_mk hi⟩,Subtype.ext g'.closed⟩
  let m := mapLoop M v
  have hNe : A γ ≠ 1 := fun h => (cuspClassPrimitive G c).property.1
    (A.injective (h.trans A.map_one.symm))
  have hPrim (b : D) (n : ℕ) (hn : 2 ≤ n) : b ^ n ≠ A γ := by
    intro h
    apply (cuspClassPrimitive G c).property.2.2 (A.symm b) n hn
    rw [← map_pow,h,A.symm_apply_apply]
  exact primitive_cyclic_quotient_loop_deck_conjugacy D d (A γ) hNe hPrim g' U' hU' hUE' m
    (fun t => hM ⟨g'.map t,hi t⟩)

end WP.V5.Local.MarkedReference
