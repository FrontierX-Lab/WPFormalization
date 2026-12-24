import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceFibreEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchSpecialFibrePairs
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceExtendPoints
/-! A geometric criterion using the two distinct components over a crossing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function AlgebraicGeometry CategoryTheory WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]

variable {S : Type} [CommRing S] [Algebra K S] [Algebra S B] [IsScalarTower K S B]
    (ρ : S →ₐ[K] K)

variable [IsDomain S] [Algebra S C] [IsScalarTower K S C] [Module.Free S B] [Module.Free S C]
    [Module.Finite S B] [Module.Finite S C] [IsAlgClosed K] (j : B →ₐ[S] C) (hj : Injective j)
    {d : S} (hd : d ≠ 0) (hc : ∀ c, d • c ∈ j.toLinearMap.range)
    {t : S} (hk : ∀ r, ρ r = 0 ↔ ∃ y, t * y = r) (ht : t ≠ 0)


variable {D E : Type} [CommRing D] [CommRing E] [Algebra K D] [Algebra K E]
    [Algebra D B] [Algebra E C] (i : D →ₐ[K] E)
    (M : Submonoid D) [IsLocalization M B] [IsLocalization (M.map i.toRingHom) C]
    (he : ∀ d, j (algebraMap D B d) = algebraMap E C (i d))

variable [IsScalarTower K D B] [IsScalarTower K E C]
    (hi : Injective i) (hf : i.toRingHom.Finite)
    [SmoothOfRelativeDimension 1 (Spec.algebraMap K E)]

include M he hi hf hj hd hc hk ht

theorem smooth_geometry [CharZero K]
    (h : ∀ f : Module.Dual S B, ∃ x, ∀ y, Algebra.trace S B (x * y) = t * f y)
    (z : Over ρ B) : SmoothAt (Spec.algebraMap K D)
      (rational (z.val.comp (IsScalarTower.toAlgHom K D B))) :=
  return_smooth i M (j.restrictScalars K) he hi hf
    (smooth_equations ρ j hj hd hc hk ht h) z.val

open IntegralCover

set_option maxHeartbeats 1200000 in
-- Pass through the semilocal algebra and descend to an open of the original curve.
theorem node_geometry [IsNoetherianRing D] [Algebra.FiniteType K E]
    (hn : ∀ P : Ideal E, ∀ _ : P.IsPrime, IsDomain (Localization.AtPrime P))
    {q : B} (hq : q ^ 2 = (algebraMap S B t) ^ 2) (h : Clears S q)
    (hp : ∀ z : Over ρ B,
      TwoBranches (RingHom.ker (z.val.comp (IsScalarTower.toAlgHom K D B)).toRingHom))
    (z : Over ρ B) :
    Nonempty (NodeNeighbourhood (Spec.algebraMap K D)
      (rational (z.val.comp (IsScalarTower.toAlgHom K D B)))) := by
  let _ := over_finite (B := B) ρ
  let u := fun y : Over ρ B => y.val.comp (IsScalarTower.toAlgHom K D B)
  have hu : Injective u := by
    intro x y hxy
    apply Subtype.ext
    apply AlgHom.coe_ringHom_injective
    exact IsLocalization.ringHom_ext M (congrArg AlgHom.toRingHom hxy)
  obtain ⟨w,hw,hw'⟩ := lift_pairs i hf.to_isIntegral hi u hu hp (fun _ P e _ => hn P e)
  let l := j.restrictScalars K
  let v := fun y : Over ρ B => y.val
  obtain ⟨a,ha,ha'⟩ := extend_points i M l he v w hw hw'
  have hm := node_equations ρ j hj hd hc hk ht hq h a ha ha'
  exact return_nodes i M l he hi hf v a Subtype.val_injective ha ha' (fun c => (hm c).mpr) z

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
