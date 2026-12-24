import Papers.WP.Proof.AlgebraicGeometry.ActualTwoRationalPointsPinchOrigin
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoRationalPointsPinchTruncations
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopPinch

/-! The actual equalizer identifies the node cotangent space with both marked cotangents. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.UniversalSmoothing.GRR.Pinch

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (f g : B →ₐ[K] K)

local notation "R" => f.equalizer g
local notation "J" => actualPinchOriginIdeal f g
local notation "L" => RingHom.ker f.toRingHom
local notation "M" => RingHom.ker g.toRingHom

def cotangentSplit : (J).Cotangent →ₗ[K] (L).Cotangent × (M).Cotangent :=
  (Ideal.mapCotangent (J) (L) (R).val (fun _ h => h.1)).prod
    (Ideal.mapCotangent (J) (M) (R).val (fun _ h => h.2))

theorem split_read (a : J) : cotangentSplit f g ((J).toCotangent a) =
    ((L).toCotangent ⟨a.val.val,a.property.1⟩,(M).toCotangent ⟨a.val.val,a.property.2⟩) := rfl

theorem split_injective (h : f ≠ g) : Function.Injective (cotangentSplit f g) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨a,rfl⟩ := (J).toCotangent_surjective u
  rw [split_read,Prod.mk_eq_zero,Ideal.toCotangent_eq_zero,Ideal.toCotangent_eq_zero] at hu
  rw [Ideal.toCotangent_eq_zero,← Ideal.Quotient.eq_zero_iff_mem]
  apply (actualTwoRationalPointsPinchTruncationIso f g h 1).injective
  apply Subtype.ext
  refine (actualTwoRationalPointsPinchTruncationIso_mk f g h 1 a).trans ?_
  rw [map_zero]
  exact Prod.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hu.1)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hu.2)

theorem split_surjective (h : f ≠ g) : Function.Surjective (cotangentSplit f g) := by
  rintro ⟨x,y⟩
  obtain ⟨x,rfl⟩ := (L).toCotangent_surjective x
  obtain ⟨y,rfl⟩ := (M).toCotangent_surjective y
  let e := actualTwoRationalPointsPinchTruncationIso f g h 1
  obtain ⟨z,hz⟩ := e.surjective
    ⟨(Ideal.Quotient.mk ((L) ^ 2) x,Ideal.Quotient.mk ((M) ^ 2) y),
      (show f x = g y from (show f x = 0 from x.2).trans (show g y = 0 from y.2).symm)⟩
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hp := congrArg Subtype.val hz
  unfold e at hp
  rw [actualTwoRationalPointsPinchTruncationIso_mk] at hp
  have hf : a.val - x.val ∈ (L) ^ 2 := Ideal.Quotient.eq.mp (congrArg Prod.fst hp)
  have hg : a.val - y.val ∈ (M) ^ 2 := Ideal.Quotient.eq.mp (congrArg Prod.snd hp)
  have ha : a ∈ (J) := by
    refine ⟨?_,?_⟩
    · exact ((L).sub_mem_iff_left x.property).mp (Ideal.pow_le_self (by decide : 2 ≠ 0) hf)
    exact ((M).sub_mem_iff_left y.property).mp (Ideal.pow_le_self (by decide : 2 ≠ 0) hg)
  refine ⟨(J).toCotangent ⟨a,ha⟩,?_⟩
  rw [split_read]
  apply Prod.ext
  · exact ((L).toCotangent_eq).mpr hf
  exact ((M).toCotangent_eq).mpr hg

def split (h : f ≠ g) : (J).Cotangent ≃ₗ[K] (L).Cotangent × (M).Cotangent :=
  LinearEquiv.ofBijective (cotangentSplit f g) ⟨split_injective f g h,split_surjective f g h⟩

end WP.AlgebraicGeometry.UniversalSmoothing.GRR.Pinch
