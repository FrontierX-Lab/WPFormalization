import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTracePairGeometry
/-! Clearing a normalization equation after localizing the covering curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function AlgebraicGeometry CategoryTheory WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]

variable {D E : Type} [CommRing D] [CommRing E] [Algebra K D] [Algebra K E]
    [Algebra D B] [Algebra E C] (i : D →ₐ[K] E)
    (M : Submonoid D) [IsLocalization M B] [IsLocalization (M.map i.toRingHom) C]
    (j : B →ₐ[K] C) (he : ∀ d, j (algebraMap D B d) = algebraMap E C (i d))

include M he in
theorem local_image {c : E} (h : ∃ b, j b = algebraMap E C c) :
    ∃ a : M, ∃ d : D, i a.val * c = i d := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨⟨d,s⟩,hs⟩ := IsLocalization.surj M b
  change b * algebraMap D B s.val = algebraMap D B d at hs
  have hh : algebraMap E C (i s.val * c) = algebraMap E C (i d) := by
    rw [map_mul,← he,← he,← hb,mul_comm,← map_mul,hs]
  obtain ⟨⟨t,ht⟩,ht'⟩ := (IsLocalization.eq_iff_exists (M.map i.toRingHom) C).mp hh
  obtain ⟨u,hu,rfl⟩ := ht
  refine ⟨(⟨u,hu⟩ : M)*s,u*d,?_⟩
  change i (u * s.val) * c = _
  rw [map_mul,mul_assoc,map_mul]
  exact ht'

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
