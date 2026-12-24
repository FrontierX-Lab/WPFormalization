import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceOrigin
/-! The trace criterion at rational closed points of the actual projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Module TensorProduct AlgebraicGeometry WP.Geometry.Prestable Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace


variable {k U S D H : Type} [Field k] [CommRing U] [CommRing S] [CommRing D] [CommRing H]
    [Algebra k U] [Algebra k S] [Algebra k D] [Algebra k H]
    [Algebra k[X] U] [Algebra k[X] S] [IsScalarTower k k[X] U] [IsScalarTower k k[X] S]
    [Algebra U S] [Algebra U D] [Algebra U H] [Algebra D H] [Algebra S H]
    [IsScalarTower U S H] [IsScalarTower U D H] [IsScalarTower k D H]
    [IsScalarTower k S H] [IsScalarTower k U S] [IsScalarTower k U D] [IsScalarTower k[X] U S]
    [IsLocalization.AtPrime S (centre k)] (s : k[X]) [IsLocalization.Away s U]
    (hs : s ∈ (centre k).primeCompl)

local notation "x₀" => algebraMap k[X] U X
local notation "x₁" => algebraMap k[X] S X

local notation "originM" => Algebra.algebraMapSubmonoid U (Ideal.primeCompl (centre k))

variable [hL : IsLocalization (Algebra.algebraMapSubmonoid D
    (Algebra.algebraMapSubmonoid U (centre k).primeCompl)) H]
  [Module.Finite U D] [Algebra.HasGoingDown U D] [_root_.IsReduced D]
  [IsAlgClosed k] [CharZero k] [IsDomain S]

include hs hL in
theorem origin_geometry
    (h : (∀ f : Dual S H, ∃ x, ∀ y, Algebra.trace S H (x * y) = x₁ * f y) ∨
      ((∃ q : H, q ^ 2 = (algebraMap S H (x₁)) ^ 2 ∧ Clears S q) ∧
        ∀ v : D →ₐ[k] k, v (algebraMap U D (x₀)) = 0 →
          IntegralCover.TwoBranches (RingHom.ker v.toRingHom)))
    (v : D →ₐ[k] k) (hv : v (algebraMap U D (x₀)) = 0) :
    SmoothAt (Spec.algebraMap k D) (rational v) ∨
      Nonempty (NodeNeighbourhood (Spec.algebraMap k D) (rational v)) := by
  let _ : IsLocalization (originM) S := localize_open _ s hs
  have hs' : s ≠ 0 := fun e => hs (e.symm ▸ Ideal.zero_mem (centre k))
  have hi : Injective (algebraMap U S) := by
    apply IsLocalization.injective S (M := (originM))
    intro x hx
    obtain ⟨p,hp,rfl⟩ := hx
    let _ : IsDomain U := IsLocalization.Away.isDomain U hs'
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro e
    have he : algebraMap k[X] S p = 0 := by
      rw [IsScalarTower.algebraMap_apply k[X] U S,e,map_zero]
    exact hp ((centre_inj (he.trans (map_zero _).symm)).symm ▸ Ideal.zero_mem (centre k))
  let _ : Nontrivial D := ⟨⟨0,1,fun e => zero_ne_one
    ((map_zero v).symm.trans ((congrArg v e).trans (map_one v)))⟩⟩
  obtain ⟨ht,ρ,hρ,hk⟩ := centre_parameter (S := S) (k := k)
  have hz : ρ (x₁) = 0 := (hρ X).trans (eval_X)
  obtain ⟨z,hz'⟩ := lift_origin (H := H) (D := D) (U := U) (originM) ρ v
    (origin_ext (U := U) s v hv ρ hz)
  rw [← hz']
  apply principal_geometry (A := U) (D := D) (originM) hi ρ hk ht s hs' _ z
  refine h.imp_right fun ⟨hq,hp⟩ => ⟨hq,fun a => hp _ ?_⟩
  change a.val (algebraMap D H (algebraMap U D (x₀))) = _
  rw [← IsScalarTower.algebraMap_apply U D H,IsScalarTower.algebraMap_apply U S H,
    ← IsScalarTower.algebraMap_apply k[X] U S,a.property,hz]

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
