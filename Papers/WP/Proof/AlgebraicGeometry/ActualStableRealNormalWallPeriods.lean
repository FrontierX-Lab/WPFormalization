import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalNamed

/-! The least positive period determines the peripheral label up to conjugation and inversion. -/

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

private theorem le_positive {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : AddSubgroup.zmultiples x = AddSubgroup.zmultiples y) : x ≤ y := by
  have h : y ∈ AddSubgroup.zmultiples x := he.symm ▸ AddSubgroup.mem_zmultiples y
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [zsmul_eq_mul] at hk
  have h₀ := pos_of_mul_pos_left (hk.symm ▸ hy : 0 < (k : ℝ) * x) hx.le
  have h₁ : 0 < k := by exact_mod_cast h₀
  have h₂ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  nlinarith

theorem wall_period (o : ℍ) (ho : o ∈ interior C) (j : BoundaryWall C) :
    ∃ i : Fin n, period o ho j l.group (L i) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨i, hi, g, rfl⟩ := cuff_exists ρ l o ho j
  exact ⟨i, period_moved hG o ho _ (actual_period ρ l o ho i hi) g⟩

theorem wall_labelled (o : ℍ) (ho : o ∈ interior C) (j : BoundaryWall C)
    {y : ℝ} (hy : period o ho j l.group y)
    {u : l.group} {x : ℝ} (hu : same (matrix o ho j u) (diagonal x)) (hx : |x| = y) :
    labelled P ((δ).symm u) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨i, hi, g, rfl⟩ := cuff_exists ρ l o ho j
  have ht := period_moved hG o ho _ (actual_period ρ l o ho i hi) g
  have he := hy.2.symm.trans ht.2
  apply cuff_generator ρ l o ho i hi g hu
  exact hx.trans (le_antisymm (le_positive hy.1 hi he) (le_positive hi hy.1 he.symm))

end WP.Geometry.HyperbolicGaps.Normal
