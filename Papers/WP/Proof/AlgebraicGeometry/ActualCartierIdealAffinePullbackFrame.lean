import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealLocalEquations

/-! A genuine affine pullback of an actual effective Cartier ideal
has its exact principal frame with the original coefficient equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.GlobalConormal
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {D X Y : Scheme.{0}} [IsAffine Y] (d : D ⟶ X) [IsClosedImmersion d]
  (f : Y ⟶ X)

set_option maxHeartbeats 1500000 in
-- Use the literal affine equation for the actual closed pullback and retain its map into the unit module.
/-- The pullback of the original Cartier ideal is framed on this
actual affine source, and its inclusion reads as the specified
original regular generator. -/
theorem actualCartierIdeal_affinePullbackFrame
    (hSource : ∀ x : X, ∃ (U : X.affineOpens) (r : Γ(X, U.val)),
      x ∈ U.val ∧ d.ker.ideal U = Ideal.span {r} ∧ r ∈ nonZeroDivisorsRight Γ(X, U.val))
    (s : Γ(Y, ⊤)) (hs : (d.ker.comap f).ideal ⟨⊤, isAffineOpen_top Y⟩ = Ideal.span {s})
    (hReg : IsRegular s) :
    ∃ a : unit Y ≅ (Scheme.Modules.pullback f).obj (ideal d),
      unitCoefficient (a.hom ≫ (Scheme.Modules.pullback f).map (inclusion d) ≫
        (unitPullbackIso f).hom) = s := by
  let τ := pullback.fst f d
  let g := pullback.snd f d
  have h : τ ≫ f = g ≫ d := pullback.condition
  have hComap : τ.ker = d.ker.comap f :=
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion d f
  have hs₀ : τ.ker.ideal ⟨⊤, isAffineOpen_top Y⟩ = Ideal.span {s} := hComap ▸ hs
  have hTarget (y : Y) : ∃ (V : Y.affineOpens) (r : Γ(Y, V.val)),
      y ∈ V.val ∧ τ.ker.ideal V = Ideal.span {r} ∧ r ∈ nonZeroDivisorsRight Γ(Y, V.val) :=
    ⟨⟨⊤, isAffineOpen_top Y⟩, s, Opens.mem_top y, hs₀,
      isRightRegular_iff_mem_nonZeroDivisorsRight.mp hReg.right⟩
  let β := beta d τ f g h
  let _ : IsIso β := cartierBeta_isIso_of_regular_local_equations d τ f g h hComap hSource hTarget
  obtain ⟨a, ha⟩ := actualAffinePrincipalIdeal_frame τ s hs₀ hReg
  refine ⟨a ≪≫ (asIso β).symm, ?_⟩
  rw [Iso.trans_hom, Category.assoc]
  have hι : β ≫ inclusion τ =
      (Scheme.Modules.pullback f).map (inclusion d) ≫ (unitPullbackIso f).hom :=
    beta_inclusion d τ f g h
  rw [← hι, ← Category.assoc]
  change unitCoefficient (a.hom ≫ (((asIso β).inv ≫ (asIso β).hom) ≫ inclusion τ)) = s
  rw [Iso.inv_hom_id, Category.id_comp]
  exact ha

end WP.AlgebraicGeometry.MarkedCurves
