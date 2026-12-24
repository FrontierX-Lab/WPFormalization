import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOrderMarked
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOrderSeparate

/-! Every peripheral word is a primitive period on the corresponding boundary axis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut


open WP.V5.Local.FullWordCut

namespace OrderTrace

variable {g : ℕ} {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))

theorem runs_cuff (i : Fin n) (hi : 0 < L i) (g : l.group) :
    Runs o ho (move hG g (cuffWall ρ i hi)) (g * δ (P.generator i) * g⁻¹) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let a := positiveFrickeNativeAxis ρ l ⟨i, hi⟩
  let b := fun s => (g : SL(2, ℝ)) • a.axis s
  let d := δ (P.generator i)
  have he : range a.axis = (cuffWall ρ i hi).val := by
    let c := axisToPSL Γ l a
    change range c.axis = axisSet (ρ.val.hom (P.generator i))
    rw [← axisSet_eq_range c.deck c.axis c.isometry c.period c.period_pos c.translates]
    exact congrArg axisSet (positiveFrickeNativeAxis_deck ρ l ⟨i, hi⟩)
  have hr : range b = (move hG g (cuffWall ρ i hi)).val := by
    change range ((fun z : ℍ => (g : SL(2, ℝ)) • z) ∘ a.axis) = _
    rw [range_comp, he]
    rfl
  have hb : Isometry b := (isometry_smul ℍ (g : SL(2, ℝ))).comp a.isometry
  have ht (s : ℝ) : ((g * d * g⁻¹ : l.group) : SL(2, ℝ)) • b s = b (s + a.period) := by
    have h : (deckEquiv l.group d).val (a.axis s) = a.axis (s + a.period) := a.translates s
    rw [deckEquiv_apply] at h
    simp only [b, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
    exact congrArg (fun z : ℍ => (g : SL(2, ℝ)) • z) h
  have hp : a.period = L i := positiveFrickeNativeAxis_period ρ l ⟨i, hi⟩
  have hy := period_moved hG o ho _ (actual_period ρ l o ho i hi) g
  obtain ⟨u, -,hu⟩ := shift_fix hG o ho _ hy 1
  rw [Int.cast_one, one_mul] at hu
  refine ⟨_,hy,?_⟩
  rcases same_primitive o ho _ hb hr ht hu (by rw [hp]) with h|h
  · rw [h] at hu
    exact Or.inl hu
  rw [h, ← matrix_inv] at hu
  right
  simpa only [inv_inv,diagonal_inv] using hu.inv

include hL in
theorem runs_label {a : Deck R.val} (ha : labelled P a) :
    ∃ j : BoundaryWall C, Runs o ho j (δ a) := by
  obtain ⟨i,d,h⟩ := ha
  refine ⟨move hG (δ d) (cuffWall ρ i (hL i)), ?_⟩
  have hu := runs_cuff ρ l o ho i (hL i) (δ d)
  rcases h with rfl|rfl
  · rwa [map_mul, map_mul, map_inv]
  rw [map_mul, map_mul, map_inv, map_inv]
  simpa only [mul_inv_rev,inv_inv,← mul_assoc] using runs_inv o ho _ hu

theorem axis_runs {a : Deck R.val} {j : BoundaryWall C}
    (ha : Runs o ho j (δ a)) : axisSet (ρ.val.hom a) = j.val := by
  obtain ⟨x,hx,h|h⟩ := ha
  · have he := wall_axis ρ l o ho j hx.1 (u := (δ a)⁻¹)
      (by rw [← matrix_inv, ← diagonal_inv]; exact h.inv)
    simpa only [map_inv, MulEquiv.symm_apply_apply,axisSet_inv] using he
  simpa only [MulEquiv.symm_apply_apply] using wall_axis ρ l o ho j hx.1 h

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
