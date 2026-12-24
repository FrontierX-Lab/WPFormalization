import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveCoordinates
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects

/-! The cusps of the actual positive bordered marking retain exactly the
original zero-length labels. Each generator is the original holonomy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Spectral
open WP.V5.Local.FN (IsParabolicPSL PeripheralSystem)

variable {R : CofiniteSurfaceGroup} {a k : ℕ} {P : PeripheralSystem R.val (a+k)}
  {x : Fin k → ℝ} (hx : ∀ i, 0 < x i)
  (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths a x))

include hx in
private theorem zeroLabel_is_cusp (j : Fin (a+k)) :
    carrierBoundaryLengths a x j = 0 → ∃ i : Fin a, j = Fin.castAdd k i := by
  revert j
  refine Fin.addCases (fun i _ => ⟨i,rfl⟩) (fun i h => ?_)
  exact ((hx i).ne' (by simpa only [carrierBoundaryLengths,Fin.append_right] using h)).elim

/-- The complete primitive parabolic catalogue on the actual mixed
holonomy group, with the original labels and no positive cuff added. -/
def markedCuspPeripherals : PeripheralSystem (BorderedWP.markedImage ρ) a where
  generator i := markedReferenceDeckEquiv ρ (P.generator (Fin.castAdd k i))
  parabolic i := by
    change IsParabolicPSL (ρ.val.hom (P.generator (Fin.castAdd k i)))
    apply (ρ.property.cusps _).mpr
    refine ⟨Fin.castAdd k i,1,1,?_,one_ne_zero,?_⟩
    · simp only [carrierBoundaryLengths,Fin.append_left]
    · simp only [zpow_one,one_mul,inv_one,mul_one]
  primitive i := by
    let e := markedReferenceDeckEquiv ρ
    let p := P.generator (Fin.castAdd k i)
    have hPrim := P.primitive (Fin.castAdd k i)
    refine ⟨?_,?_⟩
    · intro h
      exact hPrim.1 (e.injective (h.trans e.map_one.symm))
    · intro b m hm h
      apply hPrim.2 (e.symm b) m hm
      simpa only [e,map_pow,MulEquiv.symm_apply_apply] using congrArg e.symm h
  distinct i j hij := by
    let e := markedReferenceDeckEquiv ρ
    have hIJ : Fin.castAdd k i ≠ Fin.castAdd k j :=
      fun h => hij (Fin.ext (congrArg (fun i : Fin (a+k) => i.val) h))
    intro h
    apply P.distinct _ _ hIJ
    obtain ⟨b,hb | hb⟩ := h
    · exact ⟨e.symm b,Or.inl (by
        simpa only [e,map_mul,map_inv,MulEquiv.symm_apply_apply] using congrArg e.symm hb)⟩
    · exact ⟨e.symm b,Or.inr (by
        simpa only [e,map_mul,map_inv,MulEquiv.symm_apply_apply] using congrArg e.symm hb)⟩
  complete b := by
    let e := markedReferenceDeckEquiv ρ
    have hRead : ρ.val.hom (e.symm b) = (b : PSL2) :=
      congrArg Subtype.val (e.apply_symm_apply b)
    have h := ρ.property.cusps (e.symm b)
    rw [hRead] at h
    constructor
    · intro hPar
      obtain ⟨j,c,m,hj,hm,he⟩ := h.mp hPar
      obtain ⟨i,rfl⟩ := zeroLabel_is_cusp hx j hj
      refine ⟨i,e c,m,hm,?_⟩
      simpa only [map_mul,map_inv,map_zpow,MulEquiv.apply_symm_apply] using congrArg e he
    · rintro ⟨i,c,m,hm,he⟩
      apply h.mpr
      refine ⟨Fin.castAdd k i,e.symm c,m,?_,hm,?_⟩
      · simp only [carrierBoundaryLengths,Fin.append_left]
      · simpa only [e,map_mul,map_inv,map_zpow,MulEquiv.symm_apply_apply] using congrArg e.symm he

end WP.V5.Local.BorderedSource
