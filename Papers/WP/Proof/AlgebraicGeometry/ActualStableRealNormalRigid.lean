import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalEdgeDestination

/-! An actual based pair has trivial simultaneous centralizer. -/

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

def Rigid (a b : Deck R.val) : Prop := ∀ d : Deck R.val, d * a * d⁻¹ = a →
  d * b * d⁻¹ = b → d = 1

include ho in
theorem fixed_pair {A B : BoundaryWall C} (h : A ≠ B) {u : l.group}
    (ha : move hG u A = A) (hb : move hG u B = B) : u = 1 := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨i,hp⟩ := wall_period ρ l o ho A
  obtain ⟨k,hk⟩ := fix_shift hG o ho A hp u ha
  have hh : (k : ℝ) * L i = 0 := by
    by_contra hn
    exact root_free hG o ho A (actual_boundary ρ) hk hn B h hb
  rw [hh] at hk
  have he : diagonal 0 = 1 := by
    apply mul_left_cancel (a := diagonal 0)
    rw [mul_one, ← diagonal_add, add_zero]
  have hf : matrix o ho A (1 : l.group) = 1 := by simp [matrix]
  rw [he,← hf] at hk
  exact element_of_same o ho A hk

include ho l in
theorem rigid_edge (h : A ≠ B) (ha : axisSet (ρ.val.hom a) = A.val)
    (hb : axisSet (ρ.val.hom b) = B.val) : Rigid a b := by
  intro d hd he
  have hh := fixed_pair ρ l o ho h (wall_translate ρ l ha ha hd.symm)
    (wall_translate ρ l hb hb he.symm)
  exact (δ).injective (hh.trans (map_one _).symm)

include ho in
theorem rigid_bend (h : A ≠ B) (ha : axisSet (ρ.val.hom a) = A.val)
    (hb : move hG (δ b) A = B) : Rigid a b := by
  intro d hd he
  have hh := wall_translate ρ l ha ha hd.symm
  have hk : move hG (δ d) B = B := by
    rw [← hb,← move_mul,← map_mul,show d * b = b * d from mul_inv_eq_iff_eq_mul.mp he,
      map_mul,move_mul,hh]
  exact (δ).injective ((fixed_pair ρ l o ho h hh hk).trans (map_one _).symm)

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
