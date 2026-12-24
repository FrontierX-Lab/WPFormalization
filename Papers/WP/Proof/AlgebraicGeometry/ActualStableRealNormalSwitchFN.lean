import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSwitch

/-! No trace product vanishes, so the return branch is constant along the FN chart. -/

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

variable {a b c : Deck R.val}

variable {A B : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ)))}

local notation "q" => QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))

def level (a b : Deck R.val) (x : BorderedWP.MarkedClass P L) :=
  Quot.lift (fun τ : BorderedWP.MarkedRepresentation P L =>
    switch (τ.val.hom a) (τ.val.hom b)) (by
      rintro ρ τ ⟨u,h⟩
      rw [h,h]
      simpa only [inv_inv] using (switch_conj (ρ.val.hom a) (ρ.val.hom b) u⁻¹).symm) x

theorem level_cont (a b : Deck R.val) :
    Continuous (level (P := P) (L := L) a b) := by
  have he (d : Deck R.val) : Continuous (fun τ : BorderedWP.MarkedRepresentation P L =>
      τ.val.hom d) := by
    have h : Continuous (fun τ : Representation R => τ.hom d) :=
      (continuous_apply d).comp continuous_induced_dom
    exact h.comp continuous_subtype_val
  exact continuous_quot_lift _ (switch_cont.comp ((he a).prodMk (he b)))

theorem level_lift (a b : Deck R.val) :
    level a b (BorderedWP.toMarkedClass ρ) = turn (δ a).val (δ b).val := by
  have he (d : Deck R.val) : q (δ d).val = ρ.val.hom d := by
    change (QuotientGroup.mk (δ d).val : PSL2) = ρ.val.hom d
    rw [l.projects]
    exact congrArg Subtype.val (l.equivalence.apply_symm_apply (ρ.val.hom.rangeRestrict d))
  change switch (ρ.val.hom a) (ρ.val.hom b) = _
  rw [← he, ← he,switch_proj]

theorem level_ne_zero (a b : Deck R.val) :
    level a b (BorderedWP.toMarkedClass ρ) ≠ 0 := by
  let l := classicalLift (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  have hh (u : l.group) : tau u.val ≠ 0 := by
    have h := abs_trace_ge_two_of_signed_mem l.group u.val (Or.inl u.property)
    rw [Matrix.trace_fin_two] at h
    exact abs_pos.mp ((by norm_num : (0 : ℝ) < 2).trans_le h)
  rw [level_lift ρ l, turn]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hh _) (hh _))
    (hh (mixedFrickeNativeDeckEquiv ρ l b * mixedFrickeNativeDeckEquiv ρ l a)))

include F in
theorem level_transfer {a b : Deck R.val} (h : 0 < level a b (BorderedWP.toMarkedClass ρ))
    (τ : BorderedWP.MarkedRepresentation P L) : 0 < level a b (BorderedWP.toMarkedClass τ) := by
  have : PreconnectedSpace (BorderedWP.MarkedClass P L) := preconnected F
  by_contra! hz
  obtain ⟨u,hu⟩ := intermediate_value_univ₂
    (a := BorderedWP.toMarkedClass τ) (b := BorderedWP.toMarkedClass ρ)
    (level_cont a b) (continuous_const (y := (0 : ℝ))) hz h.le
  obtain ⟨σ,rfl⟩ := Quot.exists_rep u
  exact level_ne_zero σ a b hu

theorem level_conj (a b d : Deck R.val) :
    level (d * a * d⁻¹) (d * b * d⁻¹) (BorderedWP.toMarkedClass ρ) =
      level a b (BorderedWP.toMarkedClass ρ) := by
  rw [level_lift ρ (classicalLift (Deck Γ) (Γ).property.2),
    level_lift ρ (classicalLift (Deck Γ) (Γ).property.2)]
  simp only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv,turn_conj]

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
