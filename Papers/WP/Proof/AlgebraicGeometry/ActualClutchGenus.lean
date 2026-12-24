import Papers.WP.Proof.AlgebraicGeometry.ActualFieldConstantsConnected
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedUnionGenusOfRationalIntersection
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedUnionNativeH1Finite
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyIso

/-! Native first cohomology of a scheme glued at a single rational point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData
open TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch

variable {K : Type} [Field K] {X Y Z : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K

set_option maxHeartbeats 1200000 in
-- Apply the closed union formula to one rational intersection, retaining finiteness.
theorem genus_of_point (r : Z ⟶ k) [IsProper r]
    (I J : Z.IdealSheafData) (hIJ : I ⊓ J = ⊥)
    (e : k ≅ (I ⊔ J).subscheme) (he : e.hom ≫ (I ⊔ J).subschemeι ≫ r = 𝟙 _)
    (hi : Function.Bijective (GroundSections.constants (I.subschemeι ≫ r)))
    (hj : Function.Bijective (GroundSections.constants (J.subschemeι ≫ r)))
    [Module.Finite K (nativeStructureCohomology (I.subschemeι ≫ r) 1)]
    [Module.Finite K (nativeStructureCohomology (J.subschemeι ≫ r) 1)] :
    Module.Finite K (nativeStructureCohomology r 1) ∧
      Module.finrank K (nativeStructureCohomology r 1) =
        Module.finrank K (nativeStructureCohomology (I.subschemeι ≫ r) 1) +
        Module.finrank K (nativeStructureCohomology (J.subschemeι ≫ r) 1) := by
  let : CompactSpace ↥Z := QuasiCompact.compactSpace_of_compactSpace r
  let : Z.IsSeparated := ⟨by rw [← terminal.comp_from r]; infer_instance⟩
  have h₀ : (I ⊔ J).subschemeι ≫ r = e.inv := by
    apply (cancel_epi e.hom).mp
    rw [he, e.hom_inv_id]
  have : IsFinite ((I ⊔ J).subschemeι ≫ r) := by rw [h₀]; infer_instance
  refine ⟨actualClosedUnion_nativeH1_finite r I J hIJ, ?_⟩
  let A := Z.affineCover.finiteSubcover
  let i := (Fintype.equivFin A.I₀).symm
  let U (l : Fin (Fintype.card A.I₀)) := (A.f (i l)).opensRange
  have hAff (l : Fin (Fintype.card A.I₀)) : IsAffineOpen (U l) := by
    let : IsAffine (A.X (i l)) := by dsimp [A]; infer_instance
    exact isAffineOpen_opensRange (A.f (i l))
  have hCov : iSup U = ⊤ :=
    (i.surjective.iSup_comp (fun l => (A.f l).opensRange)).trans A.iSup_opensRange
  let P (_ : Unit) := k
  let E := coproductUniqueIso P ≪≫ e
  have hE (t : Unit) : (Sigma.ι P t ≫ E.hom) ≫ (I ⊔ J).subschemeι ≫ r = 𝟙 _ := by
    cases t
    simp [E, P, he]
  have h := actualClosedUnion_genus_of_rationalIntersection U r I J hIJ hCov hAff E hE hi hj
  rw [Fintype.card_unit] at h
  exact Nat.add_right_cancel h

end WP.AlgebraicGeometry.MarkedCurves.Clutch
