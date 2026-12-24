import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMonogenicFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMarkedProjection

/-! Every stable complex marked curve occurs at a table with monogenic fibres and reduced pole. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Table
local notation "U" => Spec (CommRingCat.of ℂ)

/-- The stable marked family realizes this very curve at a parameter whose multiplication
algebras are monogenic on the entire finite chart and reduced at infinity. -/
theorem monogenic_model {g n : ℕ} (hr : 2 < 2 * g + n) (D : StableMarkedCurveFamily U g n) :
    ∃ (m : ℕ) (u : U ⟶ (models hr m).base) (a : param m g →ₐ[ℂ] ℂ),
      u ≫ (models hr m).ground = 𝟙 U ∧ Nonempty (D ⟶ cartesianStableFamily (models hr m).family u) ∧
      u ≫ baseTable hr m = Spec.map (CommRingCat.ofHom a.toRingHom) ∧
      (∀ x : ℂ, Nonempty (PowerBasis ℂ (Carrier ((universal_good (weight m g) none).map a.toRingHom)
        (MvPolynomial.eval (fun i : Bool => if i then 1 else x))))) ∧
      _root_.IsReduced (Carrier ((universal_good (weight m g) none).map a.toRingHom)
        (MvPolynomial.eval (fun i : Bool => if i then 0 else 1))) := by
  obtain ⟨m,a,e,he,h⟩ := NodeChart.exists_monogenic_proj D
    (actualStableLogarithmicFiniteFrames_arbitraryBase D) hr
  obtain ⟨u,hu,hD,ha⟩ := marked_projection D a e he hr
  exact ⟨m,u,a,hu,hD,ha,h⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
