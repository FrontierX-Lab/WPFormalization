import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentConductorLine
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionCoordinates

/-! Read the original inclusion of a Cartier ideal in a frame above a principal affine open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {D X : Scheme.{0}} (d : D ⟶ X) [IsClosedImmersion d]
    (U : X.affineOpens) (r : Γ(X, U.val))

private abbrev J := ideal d
private abbrev ι := inclusion d
private abbrev O := U.val
private abbrev res {V W : X.Opens} (h : W ≤ V) := (X.presheaf.map (homOfLE h).op).hom
private abbrev coefficient (V : X.Opens) (z : Γ(J d, V)) : Γ(X, V) := (ι d).app V z

omit [IsClosedImmersion d] in
private theorem section_generator_smul {V : X.Opens} (H : V ≤ O U)
    (F : (J d).over (O U) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O U)))
    (s z : Γ(J d, V)) (hs : actualOpenFrameSections F H s = 1) :
    z = actualOpenFrameSections F H z • s := by
  apply (actualOpenFrameSections F H).injective
  rw [map_smul, hs, smul_eq_mul, mul_one]

omit [IsClosedImmersion d] in
private theorem inclusion_smul (V : X.Opens) (a : Γ(X, V)) (z : Γ(J d, V)) :
    coefficient d V (a • z) = a * coefficient d V z :=
  ((ι d).val.app (op V)).hom.map_smul a z

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1600000 in
-- Compare the actual inclusion and the module frame on the same original affine sections.
/-- In a frame of the original closed ideal, inclusion multiplies the frame coefficient
by the specified regular generator times a unit, on every original subopen. -/
theorem exists_actualClosedIdealPrincipalFrameReadout
    (hr : d.ker.ideal U = Ideal.span {r}) (hReg : r ∈ nonZeroDivisorsRight Γ(X, O U)) :
    ∃ (F : (J d).over (O U) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O U)))
        (a : Γ(X, O U)ˣ),
      ∀ (V : X.Opens) (H : V ≤ O U) (z : Γ(J d, V)),
        (show Γ(X, V) from (ι d).app V z) =
          res H (r * a.val) * actualOpenFrameSections F H z := by
  obtain ⟨E⟩ := closedImmersionIdeal_frame_from_regularGenerator d U r hr hReg
  let F := actualOpenFrame_ofScheme E
  let f := actualOpenFrameSections F (V := O U) le_rfl
  let s := f.symm 1
  have hs : f s = 1 := f.apply_symm_apply 1
  let v := coefficient d (O U) s
  have hv : v ∈ d.ker.ideal U := by
    exact (Set.ext_iff.mp (inclusion_range d U) v).mp ⟨s, rfl⟩
  have hv' : v ∈ Ideal.span {r} := hr ▸ hv
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hv'
  have hrange : r ∈ Set.range ((ι d).app (O U)) := by
    rw [inclusion_range d U, hr]
    exact Ideal.subset_span (Set.mem_singleton r)
  obtain ⟨z, hz⟩ := hrange
  let t := f z
  have hz' : z = t • s := section_generator_smul d U le_rfl F s z hs
  have hrt : r = t * v := calc
    r = coefficient d (O U) z := hz.symm
    _ = coefficient d (O U) (t • s) := congrArg (coefficient d (O U)) hz'
    _ = t * v := inclusion_smul d (O U) t s
  have hUnit : t * a = 1 := by
    apply (isRightRegular_iff_mem_nonZeroDivisorsRight.mpr hReg)
    calc
      (t * a) * r = t * (r * a) := by ac_rfl
      _ = t * v := by rw [← ha]
      _ = r := hrt.symm
      _ = 1 * r := (one_mul r).symm
  let a₀ : Γ(X, O U)ˣ := ⟨a, t, (mul_comm a t).trans hUnit, hUnit⟩
  refine ⟨F, a₀, fun V H z => ?_⟩
  let sV : Γ(J d, V) := (J d).val.map (homOfLE H).op s
  have hc : actualOpenFrameSections F H sV = 1 := by
    have hh := actualOpenFrameSections_restrict F (show O U ≤ O U from le_rfl) H s
    change actualOpenFrameSections F H sV = res H (f s) at hh
    rwa [hs, map_one] at hh
  have hInc : coefficient d V sV = res H v := by
    exact ConcreteCategory.congr_hom ((ι d).mapPresheaf.naturality (homOfLE H).op) s
  have hMul : z = actualOpenFrameSections F H z • sV :=
    section_generator_smul d U H F sV z hc
  calc
    _ = coefficient d V (actualOpenFrameSections F H z • sV) := congrArg (coefficient d V) hMul
    _ = actualOpenFrameSections F H z * coefficient d V sV :=
      inclusion_smul d V (actualOpenFrameSections F H z) sV
    _ = actualOpenFrameSections F H z * res H v :=
      congrArg (fun w : Γ(X, V) => actualOpenFrameSections F H z * w) hInc
    _ = _ := by rw [ha, mul_comm]

end WP.AlgebraicGeometry.MarkedCurves
