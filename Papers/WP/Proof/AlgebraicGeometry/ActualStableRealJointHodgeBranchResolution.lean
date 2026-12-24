import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeBranchKernel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeNative

/-! The actual singular quotient has the two-branch Koszul resolution. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.GRR

variable {R C D B : Type} [CommRing R] [CommRing C] [CommRing D] [CommRing B]
  [Algebra R B] (c : ActualAffineRelativeNodeChartMaps R C B)

local notation "J" => singular c
local notation "X₁" => x c
local notation "X₂" => y c

def branchTop : B →ₗ[B] B × B where
  toFun r := (r * X₂,-(r * X₁))
  map_add' u v := by simp [add_mul,add_comm]
  map_smul' t v := by simp [mul_assoc]

def branchMid : B × B →ₗ[B] B where
  toFun z := z.1 * X₁ + z.2 * X₂
  map_add' u v := by simp [add_mul]; ring
  map_smul' t v := by simp [mul_assoc,mul_add]

theorem top_injective : Function.Injective (branchTop c) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro r hr
  have hx : r * X₁ = 0 := neg_eq_zero.mp (congrArg Prod.snd hr)
  have hy : r * X₂ = 0 := congrArg Prod.fst hr
  have h : r • (LinearMap.id : B →ₗ[B] B) = 0 := by
    apply actualAffineNodeDifferentialFrame_comp_injective c (LinearEquiv.refl B B)
    apply LinearMap.ext
    intro ω
    have hz : actualAffineNodeDifferentialFrame c ω ∈ (J) := by
      rw [← fundamental_range]
      exact ⟨_,rfl⟩
    obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp hz
    change r * actualAffineNodeDifferentialFrame c ω = 0
    rw [← he]
    linear_combination a * hx + b * hy
  simpa using DFunLike.congr_fun h 1

theorem top_exact (ha : c.smoothing ∈ nonZeroDivisors C) :
    Function.Exact (branchTop c) (branchMid c) := by
  rintro ⟨u,v⟩
  change u * X₁ + v * X₂ = 0 ↔ _
  constructor
  · intro h
    obtain ⟨r,hy,hx⟩ := chart_coordinates_exact c ha u (-v) (by
      rw [neg_mul]; exact eq_neg_of_add_eq_zero_left h)
    exact ⟨r,Prod.ext hy (show -(r * X₁) = v by rw [hx,neg_neg])⟩
  rintro ⟨r,hr⟩
  have hu : r * X₂ = u := congrArg Prod.fst hr
  have hv : -(r * X₁) = v := congrArg Prod.snd hr
  rw [← hu,← hv]
  ring

theorem mid_exact : Function.Exact (branchMid c) (singular c).mkQ := by
  intro z
  change Ideal.Quotient.mk (J) z = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,singular,Ideal.mem_span_pair]
  constructor
  · rintro ⟨u,v,h⟩
    exact ⟨(u,v),h⟩
  rintro ⟨⟨u,v⟩,h⟩
  exact ⟨u,v,h⟩

theorem branch_resolution (ha : c.smoothing ∈ nonZeroDivisors C) :
    Function.Injective (branchTop c) ∧ Function.Exact (branchTop c) (branchMid c) ∧
    Function.Exact (branchMid c) (singular c).mkQ ∧ Function.Surjective (singular c).mkQ :=
  ⟨top_injective c,top_exact c ha,mid_exact c,(singular c).mkQ_surjective⟩

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
