import Papers.WP.Proof.AlgebraicGeometry.NativeSheafCechH1Comparison

/-! Every cocycle on the original finite cover has a primitive when the
native sheaf first cohomology vanishes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

universe u

set_option maxHeartbeats 1100000 in
-- The injective embedding and every restriction are over the original site.
/-- Vanishing of native H¹ makes every actual finite-cover one-cocycle a
coboundary on the same open cover. -/
theorem exists_finiteOpenCech_difference_of_nativeH1_zero {X : Scheme.{u}}
    [HasExt.{u} (AdditiveSheaves X)] (F : AdditiveSheaves X) (hZero : Subsingleton (F.H 1))
    {m : ℕ} (U : Fin m → X.Opens) (hU : iSup U = ⊤)
    (c : ∀ i j, F.obj.obj (op (U i ⊓ U j))) (hc : IsOpenCoverOneCocycle F U c) :
    ∃ a : ∀ i, F.obj.obj (op (U i)), ∀ i j (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j),
      abRes F hj (a j) - abRes F hi (a i) = abRes F (le_inf hi hj) (c i j) := by
  let I := Injective.under F
  let i : F ⟶ I := Injective.ι F
  let p := cokernel.π i
  let v := cokernel.condition i
  let T := ShortComplex.mk i p v
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel i }
  let : TopCat.Sheaf.IsFlasque I := additive_sheaf_isFlasque_of_injective I
  obtain ⟨q,s,hq,hs⟩ := exists_quotient_section_representing_open_cover_cocycle i p v U hU c hc
  have hLift : q ∈ (topSectionConnecting T hT).ker := hZero.elim _ 0
  rw [topSectionConnecting_ker] at hLift
  obtain ⟨w,hw⟩ := hLift
  let b (a : Fin m) := abRes I le_top w - s a
  have hb (a : Fin m) : p.hom.app (op (U a)) (b a) = 0 := by
    change p.hom.app _ (abRes I le_top w - s a) = 0
    rw [map_sub, app_abRes, hw, hq, sub_self]
  choose a ha using fun l => exists_kernel_section T hT (U l) (b l) (hb l)
  refine ⟨a,?_⟩
  intro j l W hj hl
  let : Mono i := hT.mono_f
  apply app_injective i W
  rw [map_sub, app_abRes, app_abRes, ha, ha]
  change abRes I hl (abRes I le_top w - s l) - abRes I hj (abRes I le_top w - s j) = _
  rw [map_sub,map_sub,abRes_abRes,abRes_abRes,← hs j l W hj hl]
  abel

end WP.AlgebraicGeometry.AffineH1
