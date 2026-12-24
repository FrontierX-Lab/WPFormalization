import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFacePeripheral

/-! Compact transporters on convergent families of true marked representations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped MatrixGroups Pointwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar (diagonal_val)

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal

open WP.V5.Local.Joint WP.V5.GenuineChildCut WP.V5.Local.Statements
open WP.V5.Spectral.PantsConjugacyProof
open scoped UpperHalfPlane

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {L : X → Fin n → ℝ} {N : Y → Fin n → ℝ}


variable [CompactSpace X] [CompactSpace Y]
  (M : GeometricMarkingGroup P) (ρ : ∀ x, BorderedWP.MarkedRepresentation P (L x))
  (τ : ∀ y, BorderedWP.MarkedRepresentation P (N y))

theorem compact_lifts {E : ReferencePants R P g} (F : FN.ClassicalFNCoordinates E)
    (i : Fin n) (hp : PositiveParabolicPSL (P.generator i))
    (hρ : Continuous (fun x => (ρ x).val)) (hτ : Continuous (fun y => (τ y).val))
    (hL : Continuous L) (hN : Continuous N)
    (hx : ∀ x, 0 < L x i ∨ L x = 0) (hy : ∀ y, 0 < N y i ∨ N y = 0) :
    ∃ K : Set PSL2, IsCompact K ∧ ∀ x y, 0 < L x i → L x = N y →
      ∀ (a : M.geometricAut) (c : PSL2),
        (∀ w : Deck R.val, (ρ x).val.hom (a.val w) = c * (τ y).val.hom w * c⁻¹) →
        ∃ d : Deck R.val, (ρ x).val.hom d * c ∈ K := by
  let p := P.generator i
  have h₁ (x) := peripheral F i hp (ρ x) (hx x)
  have h₂ (y) := peripheral F i hp (τ y) (hy y)
  obtain ⟨K,hK,hc⟩ := compact_conjugators
    ((continuous_representation_evaluation R p).comp hρ)
    ((continuous_representation_evaluation R p).comp hτ)
    ((continuous_apply i).comp hL) ((continuous_apply i).comp hN)
    (fun x => (h₁ x).1) (fun y => (h₂ y).1) (fun x => (h₁ x).2) (fun y => (h₂ y).2)
  refine ⟨K,hK,?_⟩
  intro x y hpos hxy a c he
  obtain ⟨j,hj⟩ := ((M.geometric_mem a.val).mp a.property).1 i
  let u := (ρ x).val.hom j⁻¹ * c
  have hu : (ρ x).val.hom p = u * (τ y).val.hom p * u⁻¹ := by
    have h := he p
    rw [show a.val p = j * p * j⁻¹ from hj,map_mul,map_mul,map_inv] at h
    calc
      _ = ((ρ x).val.hom j)⁻¹ * ((ρ x).val.hom j * (ρ x).val.hom p * ((ρ x).val.hom j)⁻¹) *
          (ρ x).val.hom j := by group
      _ = _ := by rw [h]; simp only [u,map_inv]; group
  obtain ⟨m,hm⟩ := hc x y ((ρ x).property.boundary_axial i hpos)
    ((τ y).property.boundary_axial i (hxy ▸ hpos)) hpos (congrFun hxy i) u hu
  exact ⟨p ^ m * j⁻¹,by rw [map_mul,map_zpow,mul_assoc]; exact hm⟩

def Meeting (a : MappingClass P M) (x : X) (y : Y) : Prop :=
  ∃ b : M.geometricAut, (mappingClassOf P M b)⁻¹ = a ∧
    ∃ c : PSL2, ∀ w : Deck R.val, (ρ x).val.hom (b.val w) = c * (τ y).val.hom w * c⁻¹

theorem finite_moves {E : ReferencePants R P g} (F : FN.ClassicalFNCoordinates E)
    (i : Fin n) (hp : PositiveParabolicPSL (P.generator i))
    (hρ : Continuous (fun x => (ρ x).val)) (hτ : Continuous (fun y => (τ y).val))
    (hL : Continuous L) (hN : Continuous N)
    (hx : ∀ x, 0 < L x i ∨ L x = 0) (hy : ∀ y, 0 < N y i ∨ N y = 0) :
    {a : MappingClass P M |
      ∃ x y, 0 < L x i ∧ L x = N y ∧ Meeting M ρ τ a x y}.Finite := by
  let : Group.FG (Deck R.val) := (Group.fg_iff_subgroup_fg _).mpr
    (WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
      R.val R.property.2)
  obtain ⟨K,hK,hc⟩ := compact_lifts M ρ τ F i hp hρ hτ hL hN hx hy
  let W := {b : MulAut (Deck R.val) | ∃ x ∈ (univ : Set X), ∃ y ∈ (univ : Set Y), ∃ c ∈ K,
    ∀ w : Deck R.val, (ρ x).val.hom (b w) = c * (τ y).val.hom w * c⁻¹}
  have hW : W.Finite := finite_automorphisms_of_compact_conjugating_frames
    (fun x => (ρ x).val.hom) (fun y => (τ y).val.hom) _ _ K isCompact_univ hK
    (fun w => ((continuous_representation_evaluation R w).comp hτ).continuousOn)
    (finite_words ρ hρ hL)
  let U : Set M.geometricAut := Subtype.val ⁻¹' W
  have hU : U.Finite := hW.preimage Subtype.val_injective.injOn
  refine (hU.image (fun b => (mappingClassOf P M b)⁻¹)).subset ?_
  rintro _ ⟨x,y,hx',hxy,b,rfl,c,he⟩
  obtain ⟨d,hd⟩ := hc x y hx' hxy b c he
  let j : M.geometricAut := ⟨MulAut.conj d,M.all_inner d⟩
  have hj : mappingClassOf P M j = 1 := by
    let _ : M.inner.Normal := M.inner_normal
    exact (QuotientGroup.eq_one_iff j).mpr ((M.inner_mem j).mpr ⟨d,rfl⟩)
  refine ⟨j*b,⟨x,mem_univ _,y,mem_univ _,(ρ x).val.hom d * c,hd,?_⟩,?_⟩
  · intro w
    change (ρ x).val.hom (d * b.val w * d⁻¹) =
      ((ρ x).val.hom d * c) * (τ y).val.hom w * ((ρ x).val.hom d * c)⁻¹
    rw [map_mul,map_mul,map_inv,he]
    group
  · simp only [map_mul,hj,one_mul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
