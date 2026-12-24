import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeBranchKernel

/-! The conormal frame of the singular ideal on every actual étale node chart. -/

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
local notation "Q" => B ⧸ (J)
local notation "X₁" => x c
local notation "X₂" => y c

def leftBranch : J := ⟨X₁,Ideal.subset_span (Set.mem_insert _ _)⟩
def rightBranch : J := ⟨X₂,Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩

theorem mixed_coeff (ha : c.smoothing ∈ nonZeroDivisors C) (u v : B)
    (h : u * X₁ + v * X₂ ∈ (J) ^ 2) : u ∈ (J) ∧ v ∈ (J) := by
  have he : (J) ^ 2 = (J) * Ideal.span {X₁} ⊔ (J) * Ideal.span {X₂} := by
    rw [pow_two,← Ideal.mul_sup,← Ideal.span_insert]
    rfl
  rw [he,Submodule.mem_sup] at h
  obtain ⟨p,hp,q,hq,hpq⟩ := h
  obtain ⟨r,hc,rfl⟩ := Ideal.mem_mul_span_singleton.mp hp
  obtain ⟨d,hd,rfl⟩ := Ideal.mem_mul_span_singleton.mp hq
  have h₀ : (u - r) * X₁ = (d - v) * X₂ := by
    linear_combination -hpq
  obtain ⟨l,hl,hr⟩ := chart_coordinates_exact c ha _ _ h₀
  constructor
  · rw [← sub_add_cancel u r,← hl]
    exact (J).add_mem ((J).mul_mem_left l (rightBranch c).property) hc
  rw [← sub_sub_cancel d v,← hr]
  exact (J).sub_mem hd ((J).mul_mem_left l (leftBranch c).property)

def conormal : ((Q) × (Q)) →ₗ[Q] (J).Cotangent where
  toFun p := p.1 • (J).toCotangent (leftBranch c) + p.2 • (J).toCotangent (rightBranch c)
  map_add' p q := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' t p := by simp [smul_add,mul_smul]

theorem conormal_apply (u v : B) :
    conormal c (Ideal.Quotient.mk (J) u, Ideal.Quotient.mk (J) v) =
      (J).toCotangent (u • leftBranch c + v • rightBranch c) := by
  simp only [conormal,LinearMap.coe_mk,AddHom.coe_mk,← Ideal.Quotient.algebraMap_eq,
    IsScalarTower.algebraMap_smul,map_add,map_smul]

theorem conormal_bijective (ha : c.smoothing ∈ nonZeroDivisors C) :
    Function.Bijective (conormal c) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ h
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [conormal_apply,Ideal.toCotangent_eq_zero] at h
    obtain ⟨h₁,h₂⟩ := mixed_coeff c ha u v h
    exact Prod.ext (Ideal.Quotient.eq_zero_iff_mem.mpr h₁) (Ideal.Quotient.eq_zero_iff_mem.mpr h₂)
  intro w
  obtain ⟨b,rfl⟩ := (J).toCotangent_surjective w
  obtain ⟨u,v,he⟩ := Ideal.mem_span_pair.mp b.property
  refine ⟨(Ideal.Quotient.mk (J) u,Ideal.Quotient.mk (J) v),?_⟩
  rw [conormal_apply]
  exact congrArg (J).toCotangent (Subtype.ext he)

def conormalEquiv (ha : c.smoothing ∈ nonZeroDivisors C) : ((Q) × (Q)) ≃ₗ[Q] (J).Cotangent :=
  LinearEquiv.ofBijective (conormal c) (conormal_bijective c ha)

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
