import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOrderCuff

/-! Coincidence of two labelled walls depends only on equality up to inversion. -/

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

def apart (a b : Deck R.val) : Prop := a ≠ b ∧ a ≠ b⁻¹

private theorem le_positive {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : AddSubgroup.zmultiples x = AddSubgroup.zmultiples y) : x ≤ y := by
  have h : y ∈ AddSubgroup.zmultiples x := he.symm ▸ AddSubgroup.mem_zmultiples y
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [zsmul_eq_mul] at hk
  have h₀ := pos_of_mul_pos_left (hk.symm ▸ hy : 0 < (k : ℝ) * x) hx.le
  have h₁ : 0 < k := by exact_mod_cast h₀
  have h₂ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  nlinarith


theorem run_translation {G : Subgroup SL(2, ℝ)} {U : Set ℍ}
    {p : ℍ} {hp : p ∈ interior U} {j : BoundaryWall U} {a : G} (ha : Runs p hp j a) :
    ∃ x : ℝ, period p hp j G |x| ∧ same (matrix p hp j a) (diagonal x) := by
  obtain ⟨x,hx,h|h⟩ := ha
  · exact ⟨x,by rwa [abs_of_pos hx.1],h⟩
  exact ⟨-x,by rwa [abs_neg,abs_of_pos hx.1],h⟩

theorem runs_equal {G : Subgroup SL(2, ℝ)} [IsCancelSMul G ℍ] {U : Set ℍ}
    {p : ℍ} {hp : p ∈ interior U} {j : BoundaryWall U} {a b : G}
    (ha : Runs p hp j a) (hb : Runs p hp j b) : a = b ∨ a = b⁻¹ := by
  obtain ⟨x,hx,h⟩ := run_translation ha
  obtain ⟨y,hy,k⟩ := run_translation hb
  have he := hx.2.symm.trans hy.2
  exact same_primitive p hp j (isometry_conjugateAxis _) (wallFrame_spec U p hp j).1
    (axis_of_same p hp j k) h
    (le_antisymm (le_positive hx.1 hy.1 he) (le_positive hy.1 hx.1 he.symm))

theorem runs_apart {a b : Deck R.val} {j k : BoundaryWall C}
    (ha : Runs o ho j (δ a)) (hb : Runs o ho k (δ b)) :
    j ≠ k ↔ apart a b := by
  constructor
  · intro hn
    have he := axis_runs ρ l o ho ha
    have hf := axis_runs ρ l o ho hb
    constructor
    · rintro rfl
      exact hn (Subtype.ext (he.symm.trans hf))
    rintro rfl
    rw [map_inv,axisSet_inv] at he
    exact hn (Subtype.ext (he.symm.trans hf))
  intro hne he
  subst k
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  rcases runs_equal ha hb with h|h
  · exact hne.1 ((δ).injective h)
  exact hne.2 ((δ).injective (by rw [h,map_inv]))

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
