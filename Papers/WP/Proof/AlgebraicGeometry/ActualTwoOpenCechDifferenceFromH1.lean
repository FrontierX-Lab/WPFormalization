import Papers.WP.Proof.AlgebraicGeometry.NativeSheafCechH1Comparison

/-! Vanishing of the actual first sheaf cohomology kills the obstruction to a
literal two-open Čech difference, without replacing the chosen opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

universe u

set_option maxHeartbeats 1100000 in
-- The injective resolution, its actual quotient, and their restrictions use the same site.
/-- Zero actual first sheaf cohomology makes the alternating difference on
every pair of covering opens surjective. -/
theorem exists_twoOpenCech_difference_of_nativeH1_zero {X : TopCat.{u}}
    [HasExt.{u} (AdditiveSheaves X)] (F : AdditiveSheaves X) (hZero : Subsingleton (F.H 1))
    (U : Bool → Opens X) (hU : iSup U = ⊤) (z : F.obj.obj (op (U false ⊓ U true))) :
    ∃ a₀ : F.obj.obj (op (U false)), ∃ a₁ : F.obj.obj (op (U true)),
      abRes F inf_le_right a₁ - abRes F inf_le_left a₀ = z := by
  let I := Injective.under F
  let i : F ⟶ I := Injective.ι F
  let Q := cokernel i
  let p := cokernel.π i
  let v := cokernel.condition i
  let T := ShortComplex.mk i p v
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel i }
  let W := U false ⊓ U true
  let : TopCat.Sheaf.IsFlasque I := additive_sheaf_isFlasque_of_injective I
  have hres : Function.Surjective (abRes I (inf_le_right : W ≤ U true)) :=
    (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨s, hs⟩ := hres (i.hom.app (op W) z)
  let s' : ∀ b, I.obj.obj (op (U b))
    | false => 0
    | true => s
  let q' (b : Bool) := p.hom.app (op (U b)) (s' b)
  have hq' : abRes Q (inf_le_right : W ≤ U true) (q' true) = 0 := by
    change abRes Q (inf_le_right : W ≤ U true) (p.hom.app (op (U true)) s) = 0
    rw [← app_abRes,hs]
    exact congrArg (fun f => f.hom.app (op W) z) v
  have hCompat (V : Opens X) (hv₀ : V ≤ U false) (hv₁ : V ≤ U true) :
      abRes Q hv₀ (q' false) = abRes Q hv₁ (q' true) := by
    have hqr := congrArg (abRes Q (le_inf hv₀ hv₁ : V ≤ W)) hq'
    rw [abRes_abRes,map_zero] at hqr
    change abRes Q hv₀ (p.hom.app (op (U false)) 0) = _
    rw [map_zero,map_zero,hqr]
  have hc : TopCat.Presheaf.IsCompatible Q.obj U q' := by
    intro j k
    cases j <;> cases k
    · exact congrArg (fun h => Q.obj.map h (q' false)) (Subsingleton.elim _ _)
    · exact hCompat W inf_le_left inf_le_right
    · exact (hCompat _ inf_le_right inf_le_left).symm
    · exact congrArg (fun h => Q.obj.map h (q' true)) (Subsingleton.elim _ _)
  obtain ⟨q,hq,_⟩ := TopCat.Sheaf.existsUnique_gluing' Q U ⊤
    (fun _ => homOfLE le_top) (by rw [hU]) q' hc
  have hLift : q ∈ (topSectionConnecting T hT).ker := hZero.elim _ 0
  rw [topSectionConnecting_ker] at hLift
  obtain ⟨w,hw⟩ := hLift
  let b' (b : Bool) := s' b - abRes I le_top w
  have hb (b : Bool) : p.hom.app (op (U b)) (b' b) = 0 := by
    have hqw : abRes Q le_top q = q' b := hq b
    change p.hom.app _ (s' b - abRes I le_top w) = 0
    rw [map_sub, app_abRes, hw, hqw]
    exact sub_self _
  choose a ha using fun b => exists_kernel_section T hT (U b) (b' b) (hb b)
  refine ⟨a false,a true,?_⟩
  let : Mono i := hT.mono_f
  apply app_injective i W
  rw [map_sub, app_abRes, app_abRes, ha, ha]
  change abRes I (inf_le_right : W ≤ U true) (s - abRes I le_top w) -
      abRes I (inf_le_left : W ≤ U false) (0 - abRes I le_top w) = _
  rw [map_sub,map_sub,abRes_abRes,abRes_abRes,map_zero,hs]
  abel

end WP.AlgebraicGeometry.AffineH1
