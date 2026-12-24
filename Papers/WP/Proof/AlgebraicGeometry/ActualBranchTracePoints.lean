import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceReturnGeometry
/-! Enumeration of rational points of one fibre of a finite projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Module

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]

variable {S : Type} [CommRing S] [Algebra K S] [Algebra S B] [IsScalarTower K S B]
    (ρ : S →ₐ[K] K)

def Over (B : Type) [CommRing B] [Algebra K B] [Algebra S B] :=
  {v : B →ₐ[K] K // ∀ s, v (algebraMap S B s) = ρ s}

omit [IsScalarTower K S B] in
theorem over_finite [Module.Finite S B] : Finite (Over ρ B) := by
  let _ : Algebra S K := ρ.toRingHom.toAlgebra
  let f : Over ρ B → (B →ₐ[S] K) :=
    fun v => { v.val.toRingHom with commutes' := v.property }
  apply Finite.of_injective f
  intro x y e
  exact Subtype.ext (DFunLike.ext _ _ fun b => DFunLike.congr_fun e b)

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
